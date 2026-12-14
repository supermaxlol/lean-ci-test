import OverlapHeteroExistence

/-! Stage 724 (draft): uniform price and wealth floors and a compact range for every period equilibrium, from
primitives (B3 part 2; 722 needed floors `ε` on prices and state wealth).

Primitives (uniform over parameters): savings `Smin ≤ S h`, `Σ S ≤ Sb`; beliefs `πmin ≤ π h s`; payoffs
`0 ≤ R s j ≤ Rb`; every project pays at least `r0 > 0` in some state, and in every state some project pays at least
`r0` (true with 698's storage asset, which pays 1 everywhere); costs `c j ≤ cm`; slopes `θ0 ≤ θ j`; capacities
`K0 ≤ K j`.

(i)   `holding_le`: every holding is below capacity, `u h j ≤ K j`.
(ii)  `W_le`: state wealth is at most `Rb Σ K`.
(iii) `price_floor`: every price is at least `Smin πmin r0 / (Rb Σ K)` (FOC: price ≥ reservation price, and the
      reservation price is bounded below because wealth is bounded above).
(iv)  `spend_sum`, `price_ceiling`: total spending equals total savings, so every price is at most
      `Qm = max (max (2 cm) 1) (max (2 Sb / θ0) (Sb / K0))`.
(v)   `wealth_floor`: every state wealth is at least `Smin πmin r0 / Qm` (FOC again, now with the price ceiling).
So every equilibrium lies in the compact box `q ∈ [εq, Qm]`, `u ∈ [0, K]`, and 722's floors hold with
`ε = min(price floor, wealth floor)`. With 722 (closed graph) and 651 `cont_of_unique` this gives continuity of
unique equilibria in parameters without extra hypotheses (wiring on paper).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open Finset

namespace EqFloors
open OverlapUniqueness OverlapHeteroExistence

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]
variable {θ K c : J → ℝ} {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}

/-- (i) Holdings are below capacity. -/
lemma holding_le (e : SelEq θ K c π R S q u) (h : Hh) (j : J) : u h j ≤ K j := by
  have h1 : u h j ≤ ∑ k, u k j :=
    single_le_sum (fun k _ => (e.kelly k).nonneg j) (mem_univ h)
  rw [e.clears j] at h1
  exact h1.trans (min_le_right _ _)

/-- (ii) State wealth is bounded above. -/
lemma W_le (e : SelEq θ K c π R S q u) {Rb : ℝ} (hRb : 0 ≤ Rb) (_hR0 : ∀ s j, 0 ≤ R s j)
    (hR : ∀ s j, R s j ≤ Rb) (h : Hh) (s : Sx) : W R (u h) s ≤ Rb * ∑ j, K j := by
  unfold W
  rw [mul_sum]
  exact sum_le_sum fun j _ =>
    mul_le_mul (hR s j) (holding_le e h j) ((e.kelly h).nonneg j) hRb

/-- (iii) A uniform price floor. -/
theorem price_floor (e : SelEq θ K c π R S q u) {Rb Smin πmin r0 : ℝ} (hRb : 0 ≤ Rb)
    (hR0 : ∀ s j, 0 ≤ R s j) (hR : ∀ s j, R s j ≤ Rb) (hSm : 0 ≤ Smin) (hS : ∀ h, Smin ≤ S h)
    (hπm : 0 ≤ πmin) (hπ : ∀ h s, πmin ≤ π h s) (hr0 : 0 ≤ r0) (hpay : ∀ j, ∃ s, r0 ≤ R s j)
    (h : Hh) (j : J) : Smin * (πmin * r0 / (Rb * ∑ k, K k)) ≤ q j := by
  obtain ⟨s, hs⟩ := hpay j
  have hk := e.kelly h
  have hW := hk.wpos s
  refine le_trans ?_ (hk.foc_le j)
  unfold resv
  have hterm : π h s * R s j / W R (u h) s ≤ ∑ t, π h t * R t j / W R (u h) t :=
    single_le_sum (f := fun t => π h t * R t j / W R (u h) t)
      (fun t _ => div_nonneg (mul_nonneg (hπm.trans (hπ h t)) (hR0 t j)) (hk.wpos t).le) (mem_univ s)
  have hdiv : πmin * r0 / (Rb * ∑ k, K k) ≤ π h s * R s j / W R (u h) s :=
    div_le_div₀ (mul_nonneg (hπm.trans (hπ h s)) (hR0 s j)) (mul_le_mul (hπ h s) hs hr0 (hπm.trans (hπ h s)))
      hW (W_le e hRb hR0 hR h s)
  have hnn : 0 ≤ πmin * r0 / (Rb * ∑ k, K k) := by
    have : 0 ≤ ∑ k, K k := by
      by_contra hneg; push Not at hneg
      have := W_le e hRb hR0 hR h s
      nlinarith
    positivity
  exact mul_le_mul (hS h) (hdiv.trans hterm) hnn ((hSm.trans (hS h)))

/-- (iv) Total spending equals total savings. -/
lemma spend_sum (e : SelEq θ K c π R S q u) : ∑ j, q j * ∑ h, u h j = ∑ h, S h := by
  calc ∑ j, q j * ∑ h, u h j = ∑ j, ∑ h, q j * u h j := by simp only [mul_sum]
    _ = ∑ h, ∑ j, q j * u h j := sum_comm
    _ = ∑ h, S h := sum_congr rfl fun h _ => (e.kelly h).budget

/-- (iv) A uniform price ceiling. -/
theorem price_ceiling (e : SelEq θ K c π R S q u) {Sb cm θ0 K0 : ℝ} (hSb : ∑ h, S h ≤ Sb)
    (hθ0 : 0 < θ0) (hθ : ∀ j, θ0 ≤ θ j) (hK0 : 0 < K0) (hK : ∀ j, K0 ≤ K j) (hc : ∀ j, c j ≤ cm)
    (j : J) : q j ≤ max (max (2 * cm) 1) (max (2 * Sb / θ0) (Sb / K0)) := by
  have hX : ∀ k, 0 ≤ ∑ h, u h k := fun k => sum_nonneg fun h _ => (e.kelly h).nonneg k
  have hq : 0 < q j := e.price_pos j
  have hone : q j * ∑ h, u h j ≤ Sb := by
    refine le_trans ?_ ((spend_sum e).le.trans hSb)
    exact single_le_sum (f := fun k => q k * ∑ h, u h k)
      (fun k _ => mul_nonneg (e.price_pos k).le (hX k)) (mem_univ j)
  rw [e.clears j] at hone
  unfold supplyC at hone
  rcases min_choice (θ j * max (q j - c j) 0) (K j) with hm | hm
  · rw [hm] at hone
    by_cases h2c : q j ≤ 2 * cm
    · exact le_max_of_le_left (le_max_of_le_left h2c)
    by_cases h1 : q j ≤ 1
    · exact le_max_of_le_left (le_max_of_le_right h1)
    push Not at h2c h1
    have hqc : 1 / 2 ≤ q j - c j := by linarith [hc j]
    rw [max_eq_left (by linarith)] at hone
    have hθj := hθ j
    have a1 : θ0 * (1 / 2) ≤ θ j * (q j - c j) := mul_le_mul (hθ j) hqc (by norm_num) (by linarith)
    have a2 := mul_le_mul_of_nonneg_left a1 hq.le
    have : θ0 * q j ≤ 2 * Sb := by nlinarith
    exact le_max_of_le_right (le_max_of_le_left ((le_div_iff₀ hθ0).2 (by linarith)))
  · rw [hm] at hone
    have : q j * K0 ≤ Sb := (mul_le_mul_of_nonneg_left (hK j) hq.le).trans hone
    exact le_max_of_le_right (le_max_of_le_right ((le_div_iff₀ hK0).2 this))

/-- (v) A uniform state-wealth floor. -/
theorem wealth_floor (e : SelEq θ K c π R S q u) {Qm Smin πmin r0 : ℝ} (hQ : 0 < Qm)
    (hq : ∀ j, q j ≤ Qm) (hR0 : ∀ s j, 0 ≤ R s j) (hSm : 0 ≤ Smin) (hS : ∀ h, Smin ≤ S h)
    (hπm : 0 ≤ πmin) (hπ : ∀ h s, πmin ≤ π h s) (hr0 : 0 ≤ r0) (hcov : ∀ s, ∃ j, r0 ≤ R s j)
    (h : Hh) (s : Sx) : Smin * πmin * r0 / Qm ≤ W R (u h) s := by
  obtain ⟨j, hj⟩ := hcov s
  have hk := e.kelly h
  have hW := hk.wpos s
  have hterm : π h s * R s j / W R (u h) s ≤ ∑ t, π h t * R t j / W R (u h) t :=
    single_le_sum (f := fun t => π h t * R t j / W R (u h) t)
      (fun t _ => div_nonneg (mul_nonneg (hπm.trans (hπ h t)) (hR0 t j)) (hk.wpos t).le) (mem_univ s)
  have hres : S h * (π h s * R s j / W R (u h) s) ≤ Qm := by
    refine le_trans ?_ ((hk.foc_le j).trans (hq j))
    unfold resv
    exact mul_le_mul_of_nonneg_left hterm ((hSm.trans (hS h)))
  rw [div_le_iff₀ hQ]
  have h1 : S h * (π h s * R s j) ≤ Qm * W R (u h) s := by
    rw [mul_div_assoc', div_le_iff₀ hW] at hres; linarith
  have h2 : Smin * πmin * r0 ≤ S h * (π h s * R s j) := by
    rw [mul_assoc]
    exact mul_le_mul (hS h) (mul_le_mul (hπ h s) hj hr0 (hπm.trans (hπ h s)))
      (mul_nonneg hπm hr0) (hSm.trans (hS h))
  linarith

end EqFloors

end

#print axioms EqFloors.price_floor
#print axioms EqFloors.price_ceiling
#print axioms EqFloors.wealth_floor
