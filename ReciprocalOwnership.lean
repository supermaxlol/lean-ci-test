/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Reciprocal ownership: rules that respond to the distribution they create (Stage 881)

Earlier stages fix the issuance rule and study the ownership distribution it produces
(Stages 357, 363). Here the rule is itself a state. The distribution `s_t` evolves under the rule
`λ_t`, and the rule evolves in response to the distribution:

  `s_{t+1} = f(s_t, λ_t)`,  `λ_{t+1} = g(Φ(s_t))`.

**The issuance step.** `n` households. Each date new shares equal to the fraction `γ > 0` of the
outstanding shares are issued. The fraction `λ` of them goes out pro rata and the rest equally.
Household `i`'s new share is `((1 + λ γ) s_i + (1 - λ) γ / n) / (1 + γ)`.

**Proved.**
* `issue_dev`: the deviation from equal shares is multiplied by `ρ(λ) = (1 + λ γ) / (1 + γ)`;
  `fixed_rule_closed_form`: under a fixed rule, `s_t i - 1/n = ρ ^ t (s_0 i - 1/n)`.
* `pro_rata_freezes`: pure pro rata issuance (`λ = 1`) leaves every distribution unchanged.
* `reciprocal_settles`: the **reciprocal rule** issues pro rata when every share is within `c` of
  equal, and mixes in an equal part (`λ = lo < 1`) otherwise. From any start, after some date every
  share stays within `c` of equal **and** issuance is pro rata at every later date.
* `no_fixed_rule`: if some share starts more than `c` from equal, **no fixed rule** reaches both
  goals: pro rata freezes the concentration, and every other fixed rule is never pro rata.
* `exact_macro_iff`: a macro state `φ` has an exact transition rule `G` with `φ ∘ F = G ∘ φ` if and
  only if micro states with the same macro state always have successors with the same macro state.
* `macro_not_exact`: in a two-household economy where new shares are bought with savings, the
  Herfindahl concentration index has no exact transition rule: two economies with shares
  `(4/5, 1/5)` and the same index `0.68` move to different indices when the patient household is
  the rich one rather than the poor one. `common_saving_exact`: with a common saving rate the index
  is exact (the distribution does not move). The omitted variable is the spread of patience.

**Relation to the cybernetics programme.** `exact_macro_iff` is the deterministic, intervention-free
case of `CrossScale` (exact commutation `φ ∘ F = G ∘ φ`); its stochastic analogue is lumpability and
`CrossScaleMarkov.no_chain_of_split`. The emergence gap (a joint policy viable where no restricted
one is) is `MultiAgentEvolution.cooperation_needed` there and is not repeated here.
`CoupledEndogenous` shows that switching between rules can destroy viability. That cannot happen
here, because every issuance rule with `λ ∈ [lo, 1]` is weakly contracting.

**Not claimed.** The reciprocal rule is one threshold rule, not chosen by a modelled vote; the
issuance step has no prices or production; the goal "within `c` of equal and pro rata" is one
objective among many. No stochastic aggregation result is proved here.
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace ReciprocalOwnership

variable {I : Type*} [Fintype I]

/-- Issuance step: the fraction `λ` of new shares goes pro rata, the rest equally. -/
def issue (n γ lam : ℝ) (s : I → ℝ) : I → ℝ :=
  fun i => ((1 + lam * γ) * s i + (1 - lam) * γ / n) / (1 + γ)

/-- The factor that multiplies the deviation from equal shares. -/
def rho (γ lam : ℝ) : ℝ := (1 + lam * γ) / (1 + γ)

omit [Fintype I] in
/-- **The deviation identity.** `issue - 1/n = ρ(λ) (s - 1/n)`. -/
theorem issue_dev {n γ : ℝ} (lam : ℝ) (hγ : 0 < γ) (s : I → ℝ) (i : I) :
    issue n γ lam s i - 1 / n = rho γ lam * (s i - 1 / n) := by
  have h : (1 + γ) * (1 + γ)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  unfold issue rho
  simp only [div_eq_mul_inv]
  linear_combination (1 / n) * h

theorem rho_bounds {γ lo lam : ℝ} (hγ : 0 < γ) (hlo : 0 ≤ lo) (h1 : lo ≤ lam) (h2 : lam ≤ 1) :
    0 < rho γ lo ∧ rho γ lo ≤ rho γ lam ∧ rho γ lam ≤ 1 := by
  have hp : 0 < 1 + γ := by linarith
  unfold rho
  refine ⟨div_pos (by nlinarith) hp, div_le_div_of_nonneg_right (by nlinarith) hp.le,
    (div_le_one hp).mpr (by nlinarith)⟩

theorem rho_lt_one {γ lo : ℝ} (hγ : 0 < γ) (hlo1 : lo < 1) : rho γ lo < 1 := by
  have hp : 0 < 1 + γ := by linarith
  unfold rho
  exact (div_lt_one hp).mpr (by nlinarith)

omit [Fintype I] in
/-- **Fixed rules.** Under a fixed rule `λ`, `s_t i - 1/n = ρ(λ) ^ t (s_0 i - 1/n)`. -/
theorem fixed_rule_closed_form {n γ lam : ℝ} (hγ : 0 < γ) (s : ℕ → I → ℝ)
    (hs : ∀ t, s (t + 1) = issue n γ lam (s t)) (t : ℕ) (i : I) :
    s t i - 1 / n = rho γ lam ^ t * (s 0 i - 1 / n) := by
  induction t with
  | zero => simp
  | succ t ih => rw [hs t, issue_dev lam hγ, ih, pow_succ]; ring

omit [Fintype I] in
/-- **Pro rata freezes the distribution.** -/
theorem pro_rata_freezes {n γ : ℝ} (hγ : 0 < γ) (s : I → ℝ) : issue n γ 1 s = s := by
  funext i
  have h := issue_dev (n := n) 1 hγ s i
  have hr : rho γ 1 = 1 := by unfold rho; rw [one_mul]; exact div_self (by linarith)
  rw [hr, one_mul] at h
  linarith

/-- **The reciprocal rule settles.** The rule is pro rata (`λ = 1`) when every share is within
`c` of equal and mixed (`λ = lo < 1`) otherwise; it is set from the distribution of the previous
date. From any start, after some date `T` every share stays within `c` of equal and issuance is
pro rata at every later date. -/
theorem reciprocal_settles {n γ c lo : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hlo : 0 ≤ lo)
    (hlo1 : lo < 1) (s : ℕ → I → ℝ) (lam : ℕ → ℝ) (hl0 : lo ≤ lam 0 ∧ lam 0 ≤ 1)
    (hs : ∀ t, s (t + 1) = issue n γ (lam t) (s t))
    (hl : ∀ t, lam (t + 1) = if (∀ i, |s t i - 1 / n| ≤ c) then 1 else lo) :
    ∃ T, ∀ t, T ≤ t → (∀ i, |s t i - 1 / n| ≤ c) ∧ lam (t + 1) = 1 := by
  have hlam : ∀ t, lo ≤ lam t ∧ lam t ≤ 1 := by
    intro t
    cases t with
    | zero => exact hl0
    | succ t =>
      rw [hl t]
      split_ifs
      · exact ⟨hlo1.le, le_rfl⟩
      · exact ⟨le_rfl, hlo1.le⟩
  have hstep : ∀ t i, |s (t + 1) i - 1 / n| = rho γ (lam t) * |s t i - 1 / n| := by
    intro t i
    have hb := rho_bounds hγ hlo (hlam t).1 (hlam t).2
    rw [hs t, issue_dev _ hγ, abs_mul, abs_of_pos (hb.1.trans_le hb.2.1)]
  have hmono : ∀ t i, |s (t + 1) i - 1 / n| ≤ |s t i - 1 / n| := by
    intro t i
    have hb := rho_bounds hγ hlo (hlam t).1 (hlam t).2
    rw [hstep t i]
    exact mul_le_of_le_one_left (abs_nonneg _) hb.2.2
  obtain ⟨T, hT⟩ : ∃ T, ∀ i, |s T i - 1 / n| ≤ c := by
    by_contra hno
    push Not at hno
    have hlo' : ∀ t, lam (t + 1) = lo := fun t => by
      have hn' : ¬ ∀ i, |s t i - 1 / n| ≤ c := by
        push Not
        exact hno t
      rw [hl t, ite_eq_right_of_eq_false (eq_false hn')]
    have hr := rho_bounds hγ hlo le_rfl hlo1.le
    have hdecay : ∀ k i, |s (k + 1) i - 1 / n| ≤ rho γ lo ^ k * |s 1 i - 1 / n| := by
      intro k
      induction k with
      | zero => intro i; simp
      | succ k ih =>
        intro i
        rw [hstep (k + 1) i, hlo' k, pow_succ]
        calc rho γ lo * |s (k + 1) i - 1 / n| ≤ rho γ lo * (rho γ lo ^ k * |s 1 i - 1 / n|) :=
              mul_le_mul_of_nonneg_left (ih i) hr.1.le
          _ = rho γ lo ^ k * rho γ lo * |s 1 i - 1 / n| := by ring
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ i, |s 1 i - 1 / n| := ⟨_, rfl⟩
    have hlim : Tendsto (fun k : ℕ => rho γ lo ^ k * M) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le (rho_lt_one hγ hlo1)).mul_const M
      simpa using this
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hc)).exists
    obtain ⟨i, hi⟩ := hno (k + 1)
    have hiM : |s 1 i - 1 / n| ≤ M := by
      rw [hM]
      exact Finset.single_le_sum (f := fun i => |s 1 i - 1 / n|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)
    have := mul_le_mul_of_nonneg_left hiM (pow_nonneg hr.1.le k)
    linarith [hdecay k i]
  have hstay : ∀ t, T ≤ t → ∀ i, |s t i - 1 / n| ≤ c := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hT
    | succ m _ ih => exact fun i => (hmono m i).trans (ih i)
  refine ⟨T, fun t ht => ⟨hstay t ht, ?_⟩⟩
  rw [hl t, ite_eq_left_of_eq_true (eq_true (hstay t ht))]

omit [Fintype I] in
/-- **No fixed rule reaches both goals.** If some share starts more than `c` from equal, then under
every fixed rule it is false that, from some date on, every share is within `c` of equal and the
rule is pro rata. Pro rata freezes the concentration; any other fixed rule is never pro rata. -/
theorem no_fixed_rule {n γ c lam : ℝ} (hγ : 0 < γ) (s : ℕ → I → ℝ)
    (hs : ∀ t, s (t + 1) = issue n γ lam (s t)) (h0 : ∃ i, c < |s 0 i - 1 / n|) :
    ¬ ∃ T, ∀ t, T ≤ t → (∀ i, |s t i - 1 / n| ≤ c) ∧ lam = 1 := by
  rintro ⟨T, hT⟩
  obtain ⟨hc, h1⟩ := hT T le_rfl
  subst h1
  have hfix : ∀ t, s t = s 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [hs t, pro_rata_freezes hγ, ih]
  obtain ⟨i, hi⟩ := h0
  have := hc i
  rw [hfix T] at this
  linarith

omit [Fintype I] in
/-- The reciprocal path exists: the recursion defines `s` and `λ` at every date. -/
theorem reciprocal_path_exists (n γ c lo : ℝ) (s0 : I → ℝ) (l0 : ℝ) :
    ∃ (s : ℕ → I → ℝ) (lam : ℕ → ℝ), s 0 = s0 ∧ lam 0 = l0 ∧
      (∀ t, s (t + 1) = issue n γ (lam t) (s t)) ∧
      (∀ t, lam (t + 1) = if (∀ i, |s t i - 1 / n| ≤ c) then 1 else lo) := by
  classical
  let P : ℕ → (I → ℝ) × ℝ := fun t => Nat.rec (s0, l0)
    (fun _ p => (issue n γ p.2 p.1, if (∀ i, |p.1 i - 1 / n| ≤ c) then 1 else lo)) t
  exact ⟨fun t => (P t).1, fun t => (P t).2, rfl, rfl, fun _ => rfl, fun t => by
    show (if (∀ i, |(P t).1 i - 1 / n| ≤ c) then (1 : ℝ) else lo) = _
    congr 1⟩

/-- **Exact macro models.** A macro state `φ` has an exact transition rule `G` with
`φ (F z) = G (φ z)` if and only if micro states with the same macro state always have successors
with the same macro state. -/
theorem exact_macro_iff {Z Y : Type*} (F : Z → Z) (φ : Z → Y) :
    (∃ G : Y → Y, ∀ z, φ (F z) = G (φ z)) ↔ ∀ z z', φ z = φ z' → φ (F z) = φ (F z') := by
  constructor
  · rintro ⟨G, hG⟩ z z' h
    rw [hG, hG, h]
  · intro h
    classical
    refine ⟨fun y => if hy : ∃ z, φ z = y then φ (F hy.choose) else y, fun z => ?_⟩
    dsimp only
    split_ifs with hy
    · exact h z hy.choose hy.choose_spec.symm
    · exact absurd ⟨z, rfl⟩ hy

/-- Issuance bought with savings: the fraction `g` of new shares goes out in proportion to
`sv h x h`, household `h`'s saving out of its ownership. -/
def saveStep (g : ℝ) (sv x : I → ℝ) : I → ℝ :=
  fun h => (x h + g * (sv h * x h) / ∑ k, sv k * x k) / (1 + g)

/-- The Herfindahl concentration index. -/
def herf (x : I → ℝ) : ℝ := ∑ h, x h ^ 2

/-- **The concentration index is not an exact macro state.** With two households, shares
`(4/5, 1/5)` (index `0.68`) and saving rates `(1/2, 1/4)` or `(1/4, 1/2)`, the next indices
differ (`1493/2025` against `1233/2025`), so no rule predicts the next index from the current
one. -/
theorem macro_not_exact :
    ¬ ∃ G : ℝ → ℝ, ∀ sv x : Fin 2 → ℝ, herf (saveStep 1 sv x) = G (herf x) := by
  rintro ⟨G, hG⟩
  have h1 := hG ![1 / 2, 1 / 4] ![4 / 5, 1 / 5]
  have h2 := hG ![1 / 4, 1 / 2] ![4 / 5, 1 / 5]
  rw [← h2] at h1
  norm_num [herf, saveStep, Fin.sum_univ_two] at h1

/-- **With a common saving rate the distribution does not move**, so the concentration index is
an exact macro state (`G = id`) on distributions. -/
theorem common_saving_exact {g σ : ℝ} (hg : 0 < g) (hσ : 0 < σ) (x : I → ℝ)
    (hx : ∑ k, x k = 1) : saveStep g (fun _ => σ) x = x := by
  funext h
  have hs : ∑ k, (fun _ => σ) k * x k = σ := by
    simp only
    rw [← Finset.mul_sum, hx, mul_one]
  unfold saveStep
  rw [hs, mul_div_assoc, mul_div_cancel_left₀ _ hσ.ne',
    show x h + g * x h = (1 + g) * x h by ring, mul_div_cancel_left₀ _ (by linarith)]

end ReciprocalOwnership

#print axioms ReciprocalOwnership.issue_dev
#print axioms ReciprocalOwnership.fixed_rule_closed_form
#print axioms ReciprocalOwnership.pro_rata_freezes
#print axioms ReciprocalOwnership.reciprocal_settles
#print axioms ReciprocalOwnership.no_fixed_rule
#print axioms ReciprocalOwnership.reciprocal_path_exists
#print axioms ReciprocalOwnership.exact_macro_iff
#print axioms ReciprocalOwnership.macro_not_exact
#print axioms ReciprocalOwnership.common_saving_exact
