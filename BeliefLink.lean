import IncompleteStatePrices
import BeliefGrowth

/-! Stage 644 (draft): stage 528's log-utility market DERIVED from household optimisation with firm shares.

Stage 528 took as its model that next-period wealth is `W h s = R s · S h · π h s / P s` (log rule at state prices
`P s / R s`), and left linking it to stage 522's economy (households buying firm shares) OPEN; stage 536 derived the
rule for a claims market AT GIVEN prices `P/R`, and noted that 522's prices having this form remained OPEN.

Here households buy firm shares `v h` at share prices `q` (any payoff matrix `R s j`), have log utility and beliefs
`π h` (positive, summing to one), spend their savings `S h > 0`, and each is at an interior optimum (stage 643's
`Optimum`, which allows a short-sale ban with positive holdings). Total payoff clears: `∑ h pay (v h) s = Rt s ∑ S`
(aggregate gross return `Rt s`).

(i)   `log_price` (no spanning needed): each household's share prices are `q j = ∑ s p_h s R s j` with its OWN
      state prices `p_h s = S h π h s / c_h s`; equivalently `c_h s = S h π h s / p_h s`, the log rule.
(ii)  `span_inj`: if payoffs span the states (544's spanning), state prices representing `q` are unique.
(iii) `common`: so with spanning all households have the same state prices.
(iv)  `wealth_eq`: then every household's payoff is exactly stage 528's `W Rt S π h s`, and
(v)   `price_eq`: the common state prices are exactly `P s / Rt s`.

So under spanning, stage 528's market (and everything built on it: 535's selection, 545's a.s. selection, 528's exact
growth) is the equilibrium of the firm-share economy with log households, not an assumption. Without spanning,
(i) still holds household by household, but state prices may differ across households and 528's formula need not hold.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open Finset

namespace BeliefLink
open SpannedPortfolio (pay)
open IncompleteStatePrices

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [DecidableEq J] [Fintype Hh]

/-- (i) The log rule from a single household's optimum, at its own state prices. -/
theorem log_price {π : Sx → ℝ} {R : Sx → J → ℝ} {q : J → ℝ} {w : ℝ} {Adm : Set (J → ℝ)} {v : J → ℝ}
    (hπ1 : ∑ s, π s = 1) (hw : 0 < w) (ho : Optimum π Real.log R q w Adm v) (j : J) :
    q j = ∑ s, w * π s / pay R v s * R s j := by
  have hu : ∀ c : ℝ, 0 < c → HasDerivAt Real.log c⁻¹ c := fun c hc => Real.hasDerivAt_log hc.ne'
  have hq : ∃ j₀, q j₀ ≠ 0 := by
    by_contra hc
    push Not at hc
    have := ho.budget
    simp [hc] at this
    linarith
  obtain ⟨j₀, hj₀⟩ := hq
  set lam := m π (fun c => c⁻¹) R v j₀ / q j₀ with hlam
  have hmv : ∑ i, m π (fun c => c⁻¹) R v i * v i = 1 := by
    have e : ∑ i, m π (fun c => c⁻¹) R v i * v i = ∑ s, π s * (pay R v s)⁻¹ * pay R v s := by
      unfold m
      conv_rhs => enter [2, s]; rw [show pay R v s = ∑ i, R s i * v i from rfl, mul_sum]
      simp only [sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun s _ => by simp only [SpannedPortfolio.pay]; ring
    rw [e, ← hπ1]
    exact sum_congr rfl fun s _ => by rw [mul_assoc, inv_mul_cancel₀ (ho.pos s).ne', mul_one]
  have hmq : ∑ i, m π (fun c => c⁻¹) R v i * v i = lam * w := by
    rw [← ho.budget, mul_sum]
    exact sum_congr rfl fun i _ => by rw [m_prop hu ho hj₀ i]; ring
  have hlw : lam * w = 1 := by rw [← hmq, hmv]
  have hj := m_prop hu ho hj₀ j
  rw [← hlam] at hj
  have hqj : q j = w * m π (fun c => c⁻¹) R v j := by
    rw [hj]
    calc q j = (lam * w) * q j := by rw [hlw, one_mul]
      _ = w * (lam * q j) := by ring
  rw [hqj]
  unfold m
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by rw [div_eq_mul_inv]; ring

omit [DecidableEq J] in
/-- (ii) Under spanning, state prices representing share prices are unique. -/
theorem span_inj {R : Sx → J → ℝ} (hspan : ∀ x : Sx → ℝ, ∃ v, pay R v = x) {z : Sx → ℝ}
    (hz : ∀ j, ∑ s, z s * R s j = 0) : z = 0 := by
  obtain ⟨v, hv⟩ := hspan z
  have hsq : ∑ s, z s * z s = 0 := by
    calc ∑ s, z s * z s = ∑ s, z s * pay R v s := by rw [hv]
      _ = ∑ j, v j * ∑ s, z s * R s j := by
          unfold pay
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun j _ => sum_congr rfl fun s _ => by ring
      _ = 0 := by simp [hz]
  funext s
  have := (sum_eq_zero_iff_of_nonneg fun t _ => mul_self_nonneg (z t)).1 hsq s (mem_univ s)
  simpa using mul_self_eq_zero.1 this

variable {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {q : J → ℝ} {S : Hh → ℝ} {Adm : Hh → Set (J → ℝ)}
  {v : Hh → J → ℝ}

omit [Fintype Hh] in
/-- (iii) With spanning, all households share one set of state prices. -/
theorem common (hspan : ∀ x : Sx → ℝ, ∃ v, pay R v = x) (hπ1 : ∀ h, ∑ s, π h s = 1) (hS : ∀ h, 0 < S h)
    (ho : ∀ h, Optimum (π h) Real.log R q (S h) (Adm h) (v h)) (h k : Hh) (s : Sx) :
    S h * π h s / pay R (v h) s = S k * π k s / pay R (v k) s := by
  have hz := span_inj hspan (z := fun t => S h * π h t / pay R (v h) t - S k * π k t / pay R (v k) t)
    fun j => by
      simp only [sub_mul, sum_sub_distrib]
      rw [← log_price (hπ1 h) (hS h) (ho h) j, ← log_price (hπ1 k) (hS k) (ho k) j, sub_self]
  exact sub_eq_zero.1 (congrFun hz s)

/-- (iv) Every household's payoff is stage 528's `W`. -/
theorem wealth_eq [Nonempty Hh] (hspan : ∀ x : Sx → ℝ, ∃ v, pay R v = x) (hπ : ∀ h s, 0 < π h s)
    (hπ1 : ∀ h, ∑ s, π h s = 1) (hS : ∀ h, 0 < S h)
    (ho : ∀ h, Optimum (π h) Real.log R q (S h) (Adm h) (v h)) {Rt : Sx → ℝ}
    (hclear : ∀ s, ∑ h, pay R (v h) s = Rt s * ∑ h, S h) (h : Hh) (s : Sx) :
    pay R (v h) s = BeliefGrowth.W Rt S π h s := by
  set a := S h * π h s / pay R (v h) s with ha
  have hc : ∀ k, 0 < pay R (v k) s := fun k => (ho k).pos s
  have ha0 : 0 < a := div_pos (mul_pos (hS h) (hπ h s)) (hc h)
  have hck : ∀ k, pay R (v k) s = S k * π k s / a := fun k => by
    rw [ha, common hspan hπ1 hS ho h k s, div_div_cancel₀ (mul_pos (hS k) (hπ k s)).ne']
  have hA : 0 < ∑ k, S k := sum_pos (fun k _ => hS k) univ_nonempty
  have hB : 0 < ∑ k, S k * π k s := sum_pos (fun k _ => mul_pos (hS k) (hπ k s)) univ_nonempty
  have hsum : (∑ k, S k * π k s) / a = Rt s * ∑ k, S k := by
    rw [← hclear s, sum_div]
    exact sum_congr rfl fun k _ => (hck k).symm
  have hRt : Rt s = (∑ k, S k * π k s) / (a * ∑ k, S k) := by
    field_simp at hsum ⊢
    linarith
  rw [hck h]
  unfold BeliefGrowth.W BeliefGrowth.P
  rw [hRt]
  field_simp

/-- (v) The common state prices are `P s / Rt s`. -/
theorem price_eq [Nonempty Hh] (hspan : ∀ x : Sx → ℝ, ∃ v, pay R v = x) (hπ : ∀ h s, 0 < π h s)
    (hπ1 : ∀ h, ∑ s, π h s = 1) (hS : ∀ h, 0 < S h)
    (ho : ∀ h, Optimum (π h) Real.log R q (S h) (Adm h) (v h)) {Rt : Sx → ℝ}
    (hclear : ∀ s, ∑ h, pay R (v h) s = Rt s * ∑ h, S h) (h : Hh) (_s : Sx) (j : J) :
    q j = ∑ t, BeliefGrowth.P S π t / Rt t * R t j := by
  rw [log_price (hπ1 h) (hS h) (ho h) j]
  refine sum_congr rfl fun t _ => ?_
  congr 1
  have hW := wealth_eq hspan hπ hπ1 hS ho hclear h t
  have hP := BeliefGrowth.P_pos hS hπ t
  have hc := (ho h).pos t
  have hRt : Rt t ≠ 0 := by
    intro h0
    have := hclear t
    rw [h0, zero_mul] at this
    have hpos : 0 < ∑ k, pay R (v k) t := sum_pos (fun k _ => (ho k).pos t) univ_nonempty
    linarith
  rw [hW]
  unfold BeliefGrowth.W
  field_simp [(hS h).ne', (hπ h t).ne']

end BeliefLink

end

#print axioms BeliefLink.log_price
#print axioms BeliefLink.span_inj
#print axioms BeliefLink.wealth_eq
#print axioms BeliefLink.price_eq
