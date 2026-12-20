import Mathlib

/-! Stage 807 : debt and ownership under the same physical shock.

One enterprise, finitely many states `s` with probabilities `π s ≥ 0`, revenue `R s ≥ 0` after the physical shock
(fuel shortfall, idle hardware, failed demand). It is financed in one of two ways.

* Debt with face `D ≥ 0`: the creditor receives `min D (R s)`, the owner keeps `max (R s − D) 0`, the enterprise
  defaults in state `s` exactly when `R s < D`, and the shortfall `max (D − R s) 0` is the loss someone must bear
  (the creditor, or the public if the debt is guaranteed).
* Ownership with share `α ∈ [0, 1]`: the investor receives `α R s`.

(i)   `debt_split`, `shortfall_pos_iff`: creditor plus owner receive exactly `R s`; the shortfall is positive exactly
      in the default states.
(ii)  `own_le`, `own_shortfall_zero`: the ownership obligation never exceeds revenue, so it has no default state and
      no shortfall, for every revenue whatsoever.
(iii) `equal_value`: for every debt face `D ≥ 0` (with `E R > 0`) there is an ownership share `α ∈ [0, 1]` paying the
      investor the same expected amount, `α = E[min D R] / E[R]`. The comparison below is at equal expected value.
(iv)  `shock_default_mono`, `shock_cost_mono`: a pointwise-worse shock `R' ≤ R` enlarges the debt default set and
      raises the expected shortfall; under ownership both stay empty / zero.
(v)   `public_cost_pos_iff`: if the debt is publicly guaranteed, the expected public cost `E[max (D − R) 0]` is
      positive exactly when some state with positive probability has `R s < D`.

Sharp: revenue is verifiable (with hidden effort and MLRP, debt can be the optimal contract: Stage 327); the
comparison is about default and loss incidence, not welfare; risk is moved to the investor, not removed (808). -/
noncomputable section

namespace ShockIncidence

variable {S : Type*} [Fintype S]

/-- Expectation under `π`. -/
def E (π f : S → ℝ) : ℝ := ∑ s, π s * f s

/-- Shortfall of an obligation `D` against revenue `r`. -/
def shortfall (D r : ℝ) : ℝ := max (D - r) 0

/-- Default states of debt with face `D`. -/
def defaults (D : ℝ) (R : S → ℝ) : Finset S := Finset.univ.filter (fun s => R s < D)

theorem debt_split (D r : ℝ) : min D r + max (r - D) 0 = r := by
  rcases le_total D r with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

theorem shortfall_pos_iff (D r : ℝ) : 0 < shortfall D r ↔ r < D := by
  unfold shortfall
  constructor
  · intro h
    by_contra hc
    rw [not_lt] at hc
    rw [max_eq_right (by linarith)] at h
    exact lt_irrefl _ h
  · intro h
    rw [max_eq_left (by linarith)]; linarith

theorem own_le {α r : ℝ} (hα1 : α ≤ 1) (hr : 0 ≤ r) : α * r ≤ r := by nlinarith

theorem own_shortfall_zero {α r : ℝ} (hα1 : α ≤ 1) (hr : 0 ≤ r) : shortfall (α * r) r = 0 := by
  unfold shortfall
  exact max_eq_right (by nlinarith)

theorem equal_value {π R : S → ℝ} {D : ℝ} (hπ : ∀ s, 0 ≤ π s) (hR : ∀ s, 0 ≤ R s) (hD : 0 ≤ D)
    (hE : 0 < E π R) :
    ∃ α, 0 ≤ α ∧ α ≤ 1 ∧ α * E π R = E π (fun s => min D (R s)) := by
  have h0 : 0 ≤ E π (fun s => min D (R s)) :=
    Finset.sum_nonneg (fun s _ => mul_nonneg (hπ s) (le_min hD (hR s)))
  have h1 : E π (fun s => min D (R s)) ≤ E π R :=
    Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hπ s))
  refine ⟨E π (fun s => min D (R s)) / E π R, div_nonneg h0 hE.le, (div_le_one hE).2 h1, ?_⟩
  field_simp

theorem shock_default_mono {R R' : S → ℝ} {D : ℝ} (h : ∀ s, R' s ≤ R s) :
    defaults D R ⊆ defaults D R' := by
  intro s hs
  simp only [defaults, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact lt_of_le_of_lt (h s) hs

theorem shock_cost_mono {π R R' : S → ℝ} {D : ℝ} (hπ : ∀ s, 0 ≤ π s) (h : ∀ s, R' s ≤ R s) :
    E π (fun s => shortfall D (R s)) ≤ E π (fun s => shortfall D (R' s)) :=
  Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left
    (max_le_max (by linarith [h s]) le_rfl) (hπ s))

theorem own_no_default {α : ℝ} {R : S → ℝ} (hα1 : α ≤ 1) (hR : ∀ s, 0 ≤ R s) :
    Finset.univ.filter (fun s => R s < α * R s) = ∅ := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
  exact own_le hα1 (hR s)

theorem public_cost_pos_iff {π R : S → ℝ} {D : ℝ} (hπ : ∀ s, 0 ≤ π s) :
    0 < E π (fun s => shortfall D (R s)) ↔ ∃ s, 0 < π s ∧ R s < D := by
  have hnn : ∀ s ∈ (Finset.univ : Finset S), 0 ≤ π s * shortfall D (R s) :=
    fun s _ => mul_nonneg (hπ s) (le_max_right _ _)
  unfold E
  rw [Finset.sum_pos_iff_of_nonneg hnn]
  constructor
  · rintro ⟨s, -, hs⟩
    have hsf : 0 ≤ shortfall D (R s) := le_max_right _ _
    refine ⟨s, lt_of_le_of_ne (hπ s) ?_, (shortfall_pos_iff D (R s)).1 (lt_of_le_of_ne hsf ?_)⟩
    · intro h0; rw [← h0, zero_mul] at hs; exact lt_irrefl _ hs
    · intro h0; rw [← h0, mul_zero] at hs; exact lt_irrefl _ hs
  · rintro ⟨s, hπs, hRs⟩
    exact ⟨s, Finset.mem_univ _, mul_pos hπs ((shortfall_pos_iff D (R s)).2 hRs)⟩

#print axioms ShockIncidence.debt_split
#print axioms ShockIncidence.shortfall_pos_iff
#print axioms ShockIncidence.own_le
#print axioms ShockIncidence.own_shortfall_zero
#print axioms ShockIncidence.equal_value
#print axioms ShockIncidence.shock_default_mono
#print axioms ShockIncidence.shock_cost_mono
#print axioms ShockIncidence.own_no_default
#print axioms ShockIncidence.public_cost_pos_iff

/-- Connect witness (Stage 807): `equal_value` at two equally likely states,
revenues `![0, 10]`, debt face `5`: the equal-value ownership share exists
and is exactly `1 / 2`. -/
theorem witness_equal_value :
    ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ α = 1 / 2 := by
  obtain ⟨α, h0, h1, hα⟩ := equal_value (π := ![1 / 2, 1 / 2]) (R := ![0, 10])
    (D := 5) (fun s => by fin_cases s <;> norm_num)
    (fun s => by fin_cases s <;> norm_num) (by norm_num)
    (by norm_num [E, Fin.sum_univ_two])
  refine ⟨α, h0, h1, ?_⟩
  norm_num [E, Fin.sum_univ_two] at hα
  linarith

/-- Connect NEGATIVE (Stage 807): dropping the named hypothesis `hα1`
(`α ≤ 1`) in the same model breaks `own_shortfall_zero`: an ownership claim
of `2 * 10` against revenue `10` has shortfall `10`, not `0`. -/
theorem own_shortfall_zero_NEGATIVE : ¬ shortfall (2 * 10) 10 = 0 := by
  norm_num [shortfall]

end ShockIncidence
#print axioms ShockIncidence.witness_equal_value
#print axioms ShockIncidence.own_shortfall_zero_NEGATIVE
