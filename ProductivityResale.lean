import ResaleMarket

/-! Stage 761 (draft): installed units of a different productivity (701's open item; CLOSE_PLAN_2 T8).

701 treats an installed unit of `j` and a new unit of `k` as perfect substitutes (`R s j = R s k`). Here the installed
unit has productivity `a > 0` relative to the new one: `R s j = a · R s k` in every state (`a < 1`: worn or older
technology; `a > 1`: learning by doing on the installed line).

(i)   `resv_scale`: the reservation price scales with productivity, `resv j = a · resv k`.
(ii)  `held_le_scaled`: an asset held positively is priced no higher than `a` times its scaled substitute.
(iii) `resale_eq_scaled`: if each is held positively by some household, `q j = a · q k`. The resale price of an
      installed unit equals the new-unit price per unit of EFFECTIVE capacity. 701 `resale_eq` is the case `a = 1`.
(iv)  `seller_neutral_scaled`: at `q j = a · q k`, selling `x` installed units and buying `a x` new units leaves every
      household's wealth in every state and its spending unchanged. So the no-resale loops give the same paths once
      installed capacity is counted in effective units (`a` per installed unit).

Not claimed: productivity that differs in a state-dependent way (then the two are different assets and only the
Kelly first-order conditions remain); privately known productivity (that is 716/760, lemons); existence with the
installed stock as a second traded asset in Lean.
Status: PROVED (REPL-clean 2026-12-02). -/
noncomputable section
open scoped BigOperators

namespace ProductivityResale
open OverlapUniqueness

variable {Sx J : Type*} [Fintype Sx] [Fintype J]

/-- (i) Reservation prices scale with productivity. -/
theorem resv_scale {π : Sx → ℝ} {R : Sx → J → ℝ} {S a : ℝ} {u : J → ℝ} {j k : J}
    (hjk : ∀ s, R s j = a * R s k) : resv π R S u j = a * resv π R S u k := by
  unfold resv
  simp only [hjk, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- (ii) Held positively: priced no higher than `a` times the substitute. -/
theorem held_le_scaled {π : Sx → ℝ} {R : Sx → J → ℝ} {S a : ℝ} {q u : J → ℝ} {j k : J}
    (hk : Kelly π R S q u) (ha : 0 ≤ a) (hjk : ∀ s, R s j = a * R s k) (hj : 0 < u j) :
    q j ≤ a * q k := by
  rw [← hk.foc_eq j hj, resv_scale hjk]
  exact mul_le_mul_of_nonneg_left (hk.foc_le k) ha

/-- (iii) No-arbitrage per unit of effective capacity. -/
theorem resale_eq_scaled {Hh : Type*} {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} {q : J → ℝ}
    {u : Hh → J → ℝ} (hK : ∀ h, Kelly (π h) R (S h) q (u h)) {a : ℝ} (ha : 0 < a) {j k : J}
    (hjk : ∀ s, R s j = a * R s k) {h1 h2 : Hh} (hj : 0 < u h1 j) (hk : 0 < u h2 k) :
    q j = a * q k := by
  have h1' := held_le_scaled (hK h1) ha.le hjk hj
  have hkj : ∀ s, R s k = a⁻¹ * R s j := fun s => by rw [hjk s, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  have h2' := held_le_scaled (hK h2) (inv_nonneg.mpr ha.le) hkj hk
  have : a * q k ≤ q j := by
    have := mul_le_mul_of_nonneg_left h2' ha.le
    rwa [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at this
  exact le_antisymm h1' this

/-- Sell `x` units of `j`, buy `a x` units of `k`. -/
def swapA [DecidableEq J] (u : J → ℝ) (j k : J) (a x : ℝ) : J → ℝ :=
  fun i => u i - (if i = j then x else 0) + (if i = k then a * x else 0)

omit [Fintype Sx] in
/-- (iv) At `q j = a q k` the scaled swap changes no wealth and no spending. -/
theorem seller_neutral_scaled [DecidableEq J] {R : Sx → J → ℝ} {q u : J → ℝ} {j k : J} {a : ℝ}
    (hjk : ∀ s, R s j = a * R s k) (hq : q j = a * q k) (x : ℝ) :
    (∀ s, W R (swapA u j k a x) s = W R u s) ∧ ∑ i, q i * swapA u j k a x i = ∑ i, q i * u i := by
  constructor
  · intro s
    unfold W swapA
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hjk s]
    ring
  · unfold swapA
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hq]
    ring

/-- 701 is the case `a = 1`. -/
theorem reduces_701 {Hh : Type*} {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} {q : J → ℝ}
    {u : Hh → J → ℝ} (hK : ∀ h, Kelly (π h) R (S h) q (u h)) {j k : J}
    (hjk : ∀ s, R s j = R s k) {h1 h2 : Hh} (hj : 0 < u h1 j) (hk : 0 < u h2 k) : q j = q k := by
  have := resale_eq_scaled hK one_pos (a := 1) (fun s => by rw [one_mul]; exact hjk s) hj hk
  rwa [one_mul] at this

end ProductivityResale

end

#print axioms ProductivityResale.resv_scale
#print axioms ProductivityResale.held_le_scaled
#print axioms ProductivityResale.resale_eq_scaled
#print axioms ProductivityResale.seller_neutral_scaled
#print axioms ProductivityResale.reduces_701
