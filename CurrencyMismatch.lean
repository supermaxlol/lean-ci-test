import ShockIncidence

/-! Stage 810 : foreign-currency debt against domestic revenue.

Revenue `R s ≥ 0` is earned in domestic units; debt is owed in foreign units, face `Dx ≥ 0`, and `e s > 0` is the
price of one foreign unit in domestic units in state `s` (a rise in `e` is a depreciation). Debt service costs
`e s · Dx` domestic units. An ownership claim pays the investor `α R s` domestic units.

(i)   `fx_default_iff`: the enterprise defaults exactly when `R s < e s · Dx`.
(ii)  `critical_rate`: with `Dx > 0`, it defaults exactly when the exchange rate passes the critical level
      `e s > R s / Dx`.
(iii) `depreciation_mono`, `depreciation_cost`: a depreciation in every state, `e ≤ e'`, enlarges the default set and
      raises the expected shortfall, though no physical output changed.
(iv)  `own_fx_free`: the ownership obligation does not involve `e` at all and never exceeds revenue: no exchange-rate
      path creates a default.
(v)   `investor_fx_risk`: the foreign investor's receipts in foreign units, `α R / e`, fall with depreciation: the
      currency risk is carried by the investor under ownership and by the enterprise (or the public) under debt.

Sharp: the exchange rate is exogenous here; its feedback from defaults and from net foreign-exchange flows is Part 3
(813–814). -/
noncomputable section

namespace CurrencyMismatch
open ShockIncidence

variable {S : Type*} [Fintype S]

theorem fx_default_iff (e Dx r : ℝ) : 0 < shortfall (e * Dx) r ↔ r < e * Dx :=
  shortfall_pos_iff _ _

theorem critical_rate {e Dx r : ℝ} (hD : 0 < Dx) : r < e * Dx ↔ r / Dx < e := by
  rw [div_lt_iff₀ hD]

theorem depreciation_mono {R e e' : S → ℝ} {Dx : ℝ} (hD : 0 ≤ Dx) (h : ∀ s, e s ≤ e' s) :
    Finset.univ.filter (fun s => R s < e s * Dx) ⊆ Finset.univ.filter (fun s => R s < e' s * Dx) := by
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact lt_of_lt_of_le hs (mul_le_mul_of_nonneg_right (h s) hD)

theorem depreciation_cost {π R e e' : S → ℝ} {Dx : ℝ} (hπ : ∀ s, 0 ≤ π s) (hD : 0 ≤ Dx)
    (h : ∀ s, e s ≤ e' s) :
    E π (fun s => shortfall (e s * Dx) (R s)) ≤ E π (fun s => shortfall (e' s * Dx) (R s)) :=
  Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left
    (max_le_max (by linarith [mul_le_mul_of_nonneg_right (h s) hD]) le_rfl) (hπ s))

omit [Fintype S] in
theorem own_fx_free {α : ℝ} {R : S → ℝ} (hα1 : α ≤ 1) (hR : ∀ s, 0 ≤ R s) (s : S) :
    α * R s ≤ R s ∧ shortfall (α * R s) (R s) = 0 :=
  ⟨own_le hα1 (hR s), own_shortfall_zero hα1 (hR s)⟩

theorem investor_fx_risk {α r e e' : ℝ} (hα : 0 ≤ α) (hr : 0 ≤ r) (he : 0 < e) (h : e ≤ e') :
    α * r / e' ≤ α * r / e :=
  div_le_div_of_nonneg_left (mul_nonneg hα hr) he h

#print axioms CurrencyMismatch.fx_default_iff
#print axioms CurrencyMismatch.critical_rate
#print axioms CurrencyMismatch.depreciation_mono
#print axioms CurrencyMismatch.depreciation_cost
#print axioms CurrencyMismatch.own_fx_free
#print axioms CurrencyMismatch.investor_fx_risk

end CurrencyMismatch
