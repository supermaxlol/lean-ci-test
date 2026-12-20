import Mathlib

/-!
Stage 265: a competitive equilibrium allocation lies in the core.

Exchange economy, households `I`, goods `S`, endowments `ω`, utilities `U`.  At prices
`p ≥ 0` each `x i` is optimal in the budget set `{x ≥ 0 | p · x ≤ p · ω i}`.

* `cost_strict` — a strictly preferred bundle costs strictly more than the endowment;
* `cost_weak` — under semi-strict quasi-concavity and non-satiation, a weakly preferred
  bundle costs at least the endowment;
* `not_blocked` — no coalition can reallocate its own endowments so that every member is
  at least as well off and one member strictly better off;
* `pareto_efficient` — the grand-coalition case.
-/

noncomputable section

open Finset BigOperators

namespace EquilibriumCore

variable {I S : Type*} [Fintype I] [Fintype S]

theorem dot_lin (p a b : S → ℝ) (t : ℝ) :
    ∑ s, p s * ((1 - t) * a s + t * b s)
      = (1 - t) * ∑ s, p s * a s + t * ∑ s, p s * b s := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun s _ => by ring)

theorem small_scalar (g a : ℝ) (hg : 0 < g) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t * a ≤ g := by
  have hA := abs_nonneg a
  have hden : 0 < |a| + g + 1 := by linarith
  refine ⟨g / (|a| + g + 1), div_pos hg hden, by rw [div_lt_one hden]; linarith, ?_⟩
  have h1 : g / (|a| + g + 1) * a ≤ g / (|a| + g + 1) * |a| :=
    mul_le_mul_of_nonneg_left (le_abs_self a) (div_pos hg hden).le
  have h2 : g / (|a| + g + 1) * |a| ≤ g := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith [mul_pos hg hg, mul_nonneg hg.le hA]
  linarith

theorem cost_strict (U : (S → ℝ) → ℝ) (p : S → ℝ) (w : ℝ) (x : S → ℝ)
    (hopt : ∀ x' : S → ℝ, (∀ s, 0 ≤ x' s) → ∑ s, p s * x' s ≤ w → U x' ≤ U x)
    (x' : S → ℝ) (hx' : ∀ s, 0 ≤ x' s) (h : U x < U x') : w < ∑ s, p s * x' s := by
  by_contra hc
  exact absurd (hopt x' hx' (le_of_not_gt hc)) (not_le.2 h)

theorem cost_weak (U : (S → ℝ) → ℝ)
    (hss : ∀ a b : S → ℝ, U a < U b → ∀ t : ℝ, 0 < t → t < 1 →
      U a < U (fun s => (1 - t) * a s + t * b s))
    (hns : ∀ a : S → ℝ, (∀ s, 0 ≤ a s) → ∃ b : S → ℝ, (∀ s, 0 ≤ b s) ∧ U a < U b)
    (p : S → ℝ) (w : ℝ) (x : S → ℝ)
    (hopt : ∀ x' : S → ℝ, (∀ s, 0 ≤ x' s) → ∑ s, p s * x' s ≤ w → U x' ≤ U x)
    (x' : S → ℝ) (hx' : ∀ s, 0 ≤ x' s) (h : U x ≤ U x') : w ≤ ∑ s, p s * x' s := by
  by_contra hc
  have hlt : ∑ s, p s * x' s < w := lt_of_not_ge hc
  obtain ⟨b, hb0, hb⟩ := hns x' hx'
  obtain ⟨t, ht0, ht1, ht⟩ :=
    small_scalar (w - ∑ s, p s * x' s) (∑ s, p s * b s - ∑ s, p s * x' s) (by linarith)
  have hz := hss x' b hb t ht0 ht1
  have hbud : ∑ s, p s * ((1 - t) * x' s + t * b s) ≤ w := by
    rw [dot_lin]
    linarith
  have hnn : ∀ s, 0 ≤ (1 - t) * x' s + t * b s :=
    fun s => add_nonneg (mul_nonneg (by linarith) (hx' s)) (mul_nonneg ht0.le (hb0 s))
  have := hopt _ hnn hbud
  linarith

omit [Fintype I] in
/-- **Core property.** No coalition blocks a competitive equilibrium allocation. -/
theorem not_blocked (U : I → (S → ℝ) → ℝ)
    (hss : ∀ i (a b : S → ℝ), U i a < U i b → ∀ t : ℝ, 0 < t → t < 1 →
      U i a < U i (fun s => (1 - t) * a s + t * b s))
    (hns : ∀ i (a : S → ℝ), (∀ s, 0 ≤ a s) → ∃ b : S → ℝ, (∀ s, 0 ≤ b s) ∧ U i a < U i b)
    (ω : I → S → ℝ) (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (x : I → S → ℝ)
    (hopt : ∀ i (x' : S → ℝ), (∀ s, 0 ≤ x' s) →
      ∑ s, p s * x' s ≤ ∑ s, p s * ω i s → U i x' ≤ U i (x i))
    (C : Finset I) (x' : I → S → ℝ) (hx'0 : ∀ i ∈ C, ∀ s, 0 ≤ x' i s)
    (hfeas : ∀ s, ∑ i ∈ C, x' i s ≤ ∑ i ∈ C, ω i s)
    (hweak : ∀ i ∈ C, U i (x i) ≤ U i (x' i)) :
    ∀ k ∈ C, ¬ U k (x k) < U k (x' k) := by
  intro k hk hlt
  have h1 : ∑ i ∈ C, ∑ s, p s * ω i s < ∑ i ∈ C, ∑ s, p s * x' i s :=
    Finset.sum_lt_sum
      (fun i hi => cost_weak (U i) (hss i) (hns i) p _ (x i) (hopt i) (x' i) (hx'0 i hi)
        (hweak i hi))
      ⟨k, hk, cost_strict (U k) p _ (x k) (hopt k) (x' k) (hx'0 k hk) hlt⟩
  have e1 : ∑ i ∈ C, ∑ s, p s * x' i s = ∑ s, p s * ∑ i ∈ C, x' i s := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun s _ => by rw [Finset.mul_sum])
  have e2 : ∑ i ∈ C, ∑ s, p s * ω i s = ∑ s, p s * ∑ i ∈ C, ω i s := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun s _ => by rw [Finset.mul_sum])
  have h3 : ∑ s, p s * ∑ i ∈ C, x' i s ≤ ∑ s, p s * ∑ i ∈ C, ω i s :=
    Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hfeas s) (hp s))
  rw [e1, e2] at h1
  linarith

/-- The grand-coalition case: the allocation is Pareto efficient. -/
theorem pareto_efficient (U : I → (S → ℝ) → ℝ)
    (hss : ∀ i (a b : S → ℝ), U i a < U i b → ∀ t : ℝ, 0 < t → t < 1 →
      U i a < U i (fun s => (1 - t) * a s + t * b s))
    (hns : ∀ i (a : S → ℝ), (∀ s, 0 ≤ a s) → ∃ b : S → ℝ, (∀ s, 0 ≤ b s) ∧ U i a < U i b)
    (ω : I → S → ℝ) (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (x : I → S → ℝ)
    (hopt : ∀ i (x' : S → ℝ), (∀ s, 0 ≤ x' s) →
      ∑ s, p s * x' s ≤ ∑ s, p s * ω i s → U i x' ≤ U i (x i))
    (x' : I → S → ℝ) (hx'0 : ∀ i s, 0 ≤ x' i s)
    (hfeas : ∀ s, ∑ i, x' i s ≤ ∑ i, ω i s)
    (hweak : ∀ i, U i (x i) ≤ U i (x' i)) (k : I) : ¬ U k (x k) < U k (x' k) :=
  not_blocked U hss hns ω p hp x hopt Finset.univ x' (fun i _ => hx'0 i) hfeas
    (fun i _ => hweak i) k (Finset.mem_univ k)

/-- Non-vacuity witness for `not_blocked`: two households, two goods,
common linear utility `U i x = x 0 + x 1`, endowments `![2, 1]` and
`![1, 2]`, prices `p = ![1 / 2, 1 / 2]`, equilibrium allocation equal to
the endowments, and the grand coalition reallocating to the swapped
bundles `![1, 2]` and `![2, 1]`. Every hypothesis holds and the headline
is applied to these objects. -/
theorem witness_not_blocked :
    (∀ i (a b : Fin 2 → ℝ), (fun _ x => x 0 + x 1) i a
        < (fun _ x => x 0 + x 1) i b → ∀ t : ℝ, 0 < t → t < 1 →
        (fun _ x => x 0 + x 1) i a
          < (fun _ x => x 0 + x 1) i (fun s => (1 - t) * a s + t * b s)) ∧
    (∀ i (a : Fin 2 → ℝ), (∀ s, 0 ≤ a s) →
      ∃ b : Fin 2 → ℝ, (∀ s, 0 ≤ b s) ∧
        (fun _ x => x 0 + x 1) i a < (fun _ x => x 0 + x 1) i b) ∧
    (∀ s, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) s) ∧
    (∀ i (x' : Fin 2 → ℝ), (∀ s, 0 ≤ x' s) →
      ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * x' s
        ≤ ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
            * (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) i s →
      (fun _ x => x 0 + x 1) i x'
        ≤ (fun _ x => x 0 + x 1) i
            (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) i) ∧
    (∀ i ∈ Finset.univ, ∀ s, 0 ≤
      (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) i s) ∧
    (∀ s, ∑ i ∈ Finset.univ, (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) i s
      ≤ ∑ i ∈ Finset.univ, (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) i s) ∧
    (∀ i ∈ Finset.univ, (fun _ x => x 0 + x 1) i
        (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) i
      ≤ (fun _ x => x 0 + x 1) i
        (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) i) ∧
    ∀ k ∈ Finset.univ, ¬ (fun _ x => x 0 + x 1) k
        (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) k
      < (fun _ x => x 0 + x 1) k
        (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) k := by
  have hss : ∀ i (a b : Fin 2 → ℝ), (fun _ x => x 0 + x 1) i a
        < (fun _ x => x 0 + x 1) i b → ∀ t : ℝ, 0 < t → t < 1 →
        (fun _ x => x 0 + x 1) i a
          < (fun _ x => x 0 + x 1) i (fun s => (1 - t) * a s + t * b s) := by
    intro i a b hab t ht0 _
    show a 0 + a 1 < ((1 - t) * a 0 + t * b 0) + ((1 - t) * a 1 + t * b 1)
    have h : a 0 + a 1 < b 0 + b 1 := hab
    nlinarith [mul_pos ht0 (sub_pos.2 h)]
  have hns : ∀ i (a : Fin 2 → ℝ), (∀ s, 0 ≤ a s) →
      ∃ b : Fin 2 → ℝ, (∀ s, 0 ≤ b s) ∧
        (fun _ x => x 0 + x 1) i a < (fun _ x => x 0 + x 1) i b := by
    intro i a ha
    exact ⟨fun s => a s + 1, fun s => by linarith [ha s], by
      show a 0 + a 1 < (a 0 + 1) + (a 1 + 1); linarith⟩
  have hp : ∀ s, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) s := by
    intro s; fin_cases s <;> norm_num
  have hopt : ∀ i (x' : Fin 2 → ℝ), (∀ s, 0 ≤ x' s) →
      ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * x' s
        ≤ ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
            * (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) i s →
      (fun _ x => x 0 + x 1) i x'
        ≤ (fun _ x => x 0 + x 1) i
            (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) i := by
    intro i x' _ hbud
    fin_cases i <;> simp [Fin.sum_univ_two] at hbud ⊢ <;> linarith
  have hx'0 : ∀ i ∈ Finset.univ, ∀ s, 0 ≤
      (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) i s := by
    intro i _ s; fin_cases i <;> fin_cases s <;> norm_num
  have hfeas : ∀ s, ∑ i ∈ Finset.univ,
        (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) i s
      ≤ ∑ i ∈ Finset.univ, (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) i s := by
    intro s; fin_cases s <;> norm_num [Fin.sum_univ_two]
  have hweak : ∀ i ∈ Finset.univ, (fun _ x => x 0 + x 1) i
        (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) i
      ≤ (fun _ x => x 0 + x 1) i
        (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) i := by
    intro i _; fin_cases i <;> norm_num
  exact ⟨hss, hns, hp, hopt, hx'0, hfeas, hweak,
    not_blocked _ hss hns _ _ hp _ hopt Finset.univ _ hx'0 hfeas hweak⟩

/-- NEGATIVE for `not_blocked`, dropping the named hypothesis `hopt`
(each `x i` is optimal in its budget set). The same utilities,
endowments and prices, but with the allocation `x i = ![1, 1]` for both
households, satisfy every other hypothesis for the grand coalition
reallocating to the endowments, yet household `0` is strictly better
off, so the conclusion fails. Optimality indeed fails: `![2, 1]` is
affordable for household `0` and strictly preferred to `![1, 1]`. -/
theorem not_blocked_NEGATIVE :
    (∀ i (a b : Fin 2 → ℝ), (fun _ x => x 0 + x 1) i a
        < (fun _ x => x 0 + x 1) i b → ∀ t : ℝ, 0 < t → t < 1 →
        (fun _ x => x 0 + x 1) i a
          < (fun _ x => x 0 + x 1) i (fun s => (1 - t) * a s + t * b s)) ∧
    (∀ i (a : Fin 2 → ℝ), (∀ s, 0 ≤ a s) →
      ∃ b : Fin 2 → ℝ, (∀ s, 0 ≤ b s) ∧
        (fun _ x => x 0 + x 1) i a < (fun _ x => x 0 + x 1) i b) ∧
    (∀ s, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) s) ∧
    ¬ (∀ i (x' : Fin 2 → ℝ), (∀ s, 0 ≤ x' s) →
      ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * x' s
        ≤ ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
            * (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) i s →
      (fun _ x => x 0 + x 1) i x'
        ≤ (fun _ x => x 0 + x 1) i
            (![![1, 1], ![1, 1]] : Fin 2 → Fin 2 → ℝ) i) ∧
    (∀ i ∈ Finset.univ, ∀ s, 0 ≤
      (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) i s) ∧
    (∀ s, ∑ i ∈ Finset.univ, (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) i s
      ≤ ∑ i ∈ Finset.univ, (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) i s) ∧
    (∀ i ∈ Finset.univ, (fun _ x => x 0 + x 1) i
        (![![1, 1], ![1, 1]] : Fin 2 → Fin 2 → ℝ) i
      ≤ (fun _ x => x 0 + x 1) i
        (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) i) ∧
    ¬ ∀ k ∈ Finset.univ, ¬ (fun _ x => x 0 + x 1) k
        (![![1, 1], ![1, 1]] : Fin 2 → Fin 2 → ℝ) k
      < (fun _ x => x 0 + x 1) k
        (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) k := by
  have hss : ∀ i (a b : Fin 2 → ℝ), (fun _ x => x 0 + x 1) i a
        < (fun _ x => x 0 + x 1) i b → ∀ t : ℝ, 0 < t → t < 1 →
        (fun _ x => x 0 + x 1) i a
          < (fun _ x => x 0 + x 1) i (fun s => (1 - t) * a s + t * b s) := by
    intro i a b hab t ht0 _
    show a 0 + a 1 < ((1 - t) * a 0 + t * b 0) + ((1 - t) * a 1 + t * b 1)
    have h : a 0 + a 1 < b 0 + b 1 := hab
    nlinarith [mul_pos ht0 (sub_pos.2 h)]
  have hns : ∀ i (a : Fin 2 → ℝ), (∀ s, 0 ≤ a s) →
      ∃ b : Fin 2 → ℝ, (∀ s, 0 ≤ b s) ∧
        (fun _ x => x 0 + x 1) i a < (fun _ x => x 0 + x 1) i b := by
    intro i a ha
    exact ⟨fun s => a s + 1, fun s => by linarith [ha s], by
      show a 0 + a 1 < (a 0 + 1) + (a 1 + 1); linarith⟩
  refine ⟨hss, hns, fun s => by fin_cases s <;> norm_num, ?_,
    fun i _ s => by fin_cases i <;> fin_cases s <;> norm_num,
    fun s => le_rfl,
    fun i _ => by fin_cases i <;> norm_num, ?_⟩
  · intro hopt
    have h := hopt 0 ![2, 1] (fun s => by fin_cases s <;> norm_num)
      (by norm_num [Fin.sum_univ_two])
    norm_num at h
  · intro hcon
    have h := hcon 0 (Finset.mem_univ 0)
    norm_num at h

end EquilibriumCore

end

#print axioms EquilibriumCore.cost_strict
#print axioms EquilibriumCore.cost_weak
#print axioms EquilibriumCore.not_blocked
#print axioms EquilibriumCore.pareto_efficient
#print axioms EquilibriumCore.witness_not_blocked
#print axioms EquilibriumCore.not_blocked_NEGATIVE
