import PricedIssuance

/-! Stage 470 (draft): issue prices determined jointly with contributions.

Stage 459 took the issue-price path `p_s` as given. Here the price is set inside the model as
value per unit (net asset value): `p_t = V_t / N_t`. Contributions `C = Σ c_i` buy
`C / p_t` new units at that price and add `C` to firm value; existing value grows by a factor
`q ≥ 1` (retained output or revaluation):

  `V_{t+1} = q V_t + C`,   `N_{t+1} = N_t + C · N_t / V_t`.

(i) `N_eq_S`: the jointly determined unit count equals stage 459's `N0 + C · S_t`, with
    `S_t = Σ_{s<t} 1/p_s`, so stage 459's share formulas apply to this price path.
(ii) `nav_constant_price`, `nav_wash_out` (`q = 1`, value grows only by contributions):
     the price stays at `V0/N0` forever, so `S_t → ∞` and shares → `c_i / C`; initial
     endowments wash out.
(iii) `V_ge`, `N_le`, `sumCV_le`, `inv_p_le`, `S_converges`, `nav_persist` (`q > 1`): value
      grows at least geometrically, the unit count stays bounded, `Σ 1/p_s < ∞`, and shares
      converge to `(u0_i + L c_i)/(N0 + L C)` for some finite `L ≥ 0`; initial endowments
      persist.

So under value-per-unit pricing, whether contributions eventually dilute initial owners is
decided by whether existing value grows on its own (`q > 1`) or not (`q = 1`).

Not proved: the exact value of `L`; prices set by a market-clearing condition other than
value per unit; strategic choice of contributions given the price. -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace NavPricedIssuance
open PricedIssuance

/-- Firm value. -/
def V (q C V0 : ℝ) : ℕ → ℝ
  | 0 => V0
  | t + 1 => q * V q C V0 t + C

/-- Units outstanding: contributions buy units at value per unit. -/
def N (q C V0 N0 : ℝ) : ℕ → ℝ
  | 0 => N0
  | t + 1 => N q C V0 N0 t + C * (N q C V0 N0 t / V q C V0 t)

/-- Issue price = value per unit. -/
def p (q C V0 N0 : ℝ) (t : ℕ) : ℝ := V q C V0 t / N q C V0 N0 t

variable {q C V0 N0 : ℝ}

theorem N_eq_S (t : ℕ) : N q C V0 N0 t = N0 + C * S (p q C V0 N0) t := by
  induction t with
  | zero => simp [N, S]
  | succ t ih =>
    have hS : S (p q C V0 N0) (t + 1) = S (p q C V0 N0) t + N q C V0 N0 t / V q C V0 t := by
      unfold S; rw [Finset.sum_range_succ]; unfold p; rw [one_div_div]
    rw [hS, N, ih]; ring

theorem V_ge (hq : 1 ≤ q) (hC : 0 ≤ C) (_hV0 : 0 < V0) (t : ℕ) : q ^ t * V0 ≤ V q C V0 t := by
  induction t with
  | zero => simp [V]
  | succ t ih =>
    rw [V, pow_succ]
    have hq0 : 0 ≤ q := by linarith
    nlinarith [mul_le_mul_of_nonneg_left ih hq0]

theorem V_pos (hq : 1 ≤ q) (hC : 0 ≤ C) (hV0 : 0 < V0) (t : ℕ) : 0 < V q C V0 t :=
  lt_of_lt_of_le (mul_pos (pow_pos (by linarith) t) hV0) (V_ge hq hC hV0 t)

theorem N_pos (hq : 1 ≤ q) (hC : 0 ≤ C) (hV0 : 0 < V0) (hN0 : 0 < N0) (t : ℕ) :
    0 < N q C V0 N0 t := by
  induction t with
  | zero => simpa [N] using hN0
  | succ t ih =>
    have h1 : 0 ≤ C * (N q C V0 N0 t / V q C V0 t) :=
      mul_nonneg hC (div_nonneg ih.le (V_pos hq hC hV0 t).le)
    rw [N]; linarith

theorem N_le (hq : 1 ≤ q) (hC : 0 ≤ C) (hV0 : 0 < V0) (hN0 : 0 < N0) (t : ℕ) :
    N q C V0 N0 t ≤ N0 * Real.exp (∑ s ∈ Finset.range t, C / V q C V0 s) := by
  induction t with
  | zero => simp [N]
  | succ t ih =>
    have hV := V_pos hq hC hV0 t
    have e : N q C V0 N0 (t + 1) = N q C V0 N0 t * (1 + C / V q C V0 t) := by
      rw [N]; ring
    rw [e, Finset.sum_range_succ, Real.exp_add, ← mul_assoc]
    have h1 : 1 + C / V q C V0 t ≤ Real.exp (C / V q C V0 t) := by
      have := Real.add_one_le_exp (C / V q C V0 t); linarith
    have h2 : 0 ≤ 1 + C / V q C V0 t := by have := div_nonneg hC hV.le; linarith
    exact mul_le_mul ih h1 h2 (mul_pos hN0 (Real.exp_pos _)).le

theorem sumCV_le (hq : 1 < q) (hC : 0 ≤ C) (hV0 : 0 < V0) (t : ℕ) :
    ∑ s ∈ Finset.range t, C / V q C V0 s ≤ C / V0 * (1 - q⁻¹)⁻¹ := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 ≤ q⁻¹ := inv_nonneg.2 hq0.le
  have hr1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hg := (summable_geometric_of_lt_one hr0 hr1).mul_left (C / V0)
  calc ∑ s ∈ Finset.range t, C / V q C V0 s
      ≤ ∑ s ∈ Finset.range t, C / V0 * q⁻¹ ^ s := Finset.sum_le_sum fun s _ => by
        have hle := V_ge hq.le hC hV0 s
        have hp : 0 < q ^ s * V0 := mul_pos (pow_pos hq0 s) hV0
        calc C / V q C V0 s ≤ C / (q ^ s * V0) := div_le_div_of_nonneg_left hC hp hle
          _ = C / V0 * q⁻¹ ^ s := by
            rw [inv_pow, mul_comm (q ^ s) V0, ← div_div, div_eq_mul_inv (C / V0) (q ^ s)]
    _ ≤ ∑' s, C / V0 * q⁻¹ ^ s :=
        hg.sum_le_tsum _ (fun s _ => mul_nonneg (div_nonneg hC hV0.le) (pow_nonneg hr0 s))
    _ = C / V0 * (1 - q⁻¹)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]

theorem inv_p_le (hq : 1 < q) (hC : 0 ≤ C) (hV0 : 0 < V0) (hN0 : 0 < N0) (s : ℕ) :
    1 / p q C V0 N0 s ≤ N0 * Real.exp (C / V0 * (1 - q⁻¹)⁻¹) / V0 * q⁻¹ ^ s := by
  have hV := V_pos hq.le hC hV0 s
  have hNle := le_trans (N_le hq.le hC hV0 hN0 s)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (sumCV_le hq hC hV0 s)) hN0.le)
  have hVge := V_ge hq.le hC hV0 s
  have hq0 : 0 < q := by linarith
  have hqs : 0 < q ^ s * V0 := mul_pos (pow_pos hq0 s) hV0
  unfold p; rw [one_div_div]
  set E := N0 * Real.exp (C / V0 * (1 - q⁻¹)⁻¹)
  have hE : 0 ≤ E := (mul_pos hN0 (Real.exp_pos _)).le
  calc N q C V0 N0 s / V q C V0 s ≤ E / V q C V0 s := div_le_div_of_nonneg_right hNle hV.le
    _ ≤ E / (q ^ s * V0) := div_le_div_of_nonneg_left hE hqs hVge
    _ = E / V0 * q⁻¹ ^ s := by
      rw [inv_pow, mul_comm (q ^ s) V0, ← div_div, div_eq_mul_inv (E / V0) (q ^ s)]

theorem S_converges (hq : 1 < q) (hC : 0 ≤ C) (hV0 : 0 < V0) (hN0 : 0 < N0) :
    ∃ L, 0 ≤ L ∧ Tendsto (S (p q C V0 N0)) atTop (𝓝 L) := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 ≤ q⁻¹ := inv_nonneg.2 hq0.le
  have hr1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hnn : ∀ s, 0 ≤ 1 / p q C V0 N0 s := fun s => by
    unfold p; rw [one_div_div]
    exact div_nonneg (N_pos hq.le hC hV0 hN0 s).le (V_pos hq.le hC hV0 s).le
  have hsum : Summable (fun s => 1 / p q C V0 N0 s) :=
    Summable.of_nonneg_of_le hnn (inv_p_le hq hC hV0 hN0)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left _)
  exact ⟨∑' s, 1 / p q C V0 N0 s, tsum_nonneg hnn, hsum.hasSum.tendsto_sum_nat⟩

theorem nav_constant_price (hC : 0 ≤ C) (hV0 : 0 < V0) (hN0 : 0 < N0) (t : ℕ) :
    p 1 C V0 N0 t = V0 / N0 := by
  have key : N 1 C V0 N0 t * V0 = N0 * V 1 C V0 t := by
    induction t with
    | zero => simp [N, V]
    | succ t ih =>
      have hV := V_pos le_rfl hC hV0 t
      have e : N 1 C V0 N0 t * V0 / V 1 C V0 t = N0 := by
        rw [ih, mul_div_assoc, div_self hV.ne', mul_one]
      calc N 1 C V0 N0 (t + 1) * V0
          = N 1 C V0 N0 t * V0 + C * (N 1 C V0 N0 t * V0 / V 1 C V0 t) := by rw [N]; ring
        _ = N0 * V 1 C V0 (t + 1) := by rw [e, ih, V]; ring
  unfold p
  rw [div_eq_div_iff (N_pos le_rfl hC hV0 hN0 t).ne' hN0.ne']
  linear_combination -key

variable {H : Type*} [Fintype H]

theorem nav_wash_out {u0 c : H → ℝ} (hN : 0 < ∑ i, u0 i) (hC : 0 < ∑ i, c i) (hV0 : 0 < V0)
    (i : H) :
    Tendsto (fun t => share u0 c (S (p 1 (∑ j, c j) V0 (∑ j, u0 j)) t) i) atTop
      (𝓝 (c i / ∑ k, c k)) := by
  have hS : ∀ t : ℕ, S (p 1 (∑ j, c j) V0 (∑ j, u0 j)) t = t * ((∑ j, u0 j) / V0) := fun t => by
    unfold S
    simp only [nav_constant_price hC.le hV0 hN, one_div_div, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  have hf : S (p 1 (∑ j, c j) V0 (∑ j, u0 j)) = fun t : ℕ => (t : ℝ) * ((∑ j, u0 j) / V0) :=
    funext hS
  refine slow_prices_wash_out hN hC
    (fun t => by rw [hS]; exact mul_nonneg (Nat.cast_nonneg t) (div_pos hN hV0).le) ?_ i
  rw [hf]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos hN hV0)

theorem nav_persist {u0 c : H → ℝ} (hN : 0 < ∑ i, u0 i) (hC : 0 < ∑ i, c i) (hV0 : 0 < V0)
    (hq : 1 < q) :
    ∃ L, 0 ≤ L ∧ ∀ i, Tendsto (fun t => share u0 c (S (p q (∑ j, c j) V0 (∑ j, u0 j)) t) i)
      atTop (𝓝 ((u0 i + L * c i) / (∑ j, u0 j + L * ∑ j, c j))) := by
  obtain ⟨L, hL, hT⟩ := S_converges hq hC.le hV0 hN
  exact ⟨L, hL, fun i => fast_prices_persist hN hC hL hT i⟩

end NavPricedIssuance

end

#print axioms NavPricedIssuance.N_eq_S
#print axioms NavPricedIssuance.V_ge
#print axioms NavPricedIssuance.N_le
#print axioms NavPricedIssuance.sumCV_le
#print axioms NavPricedIssuance.inv_p_le
#print axioms NavPricedIssuance.S_converges
#print axioms NavPricedIssuance.nav_constant_price
#print axioms NavPricedIssuance.nav_wash_out
#print axioms NavPricedIssuance.nav_persist
