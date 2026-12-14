import TrancheContract

/-! Stage 820 : the dividend `D`, the seller's valuation `v_s` and the tranche price from production.

803 takes the tranche dividend `d` and the seller's valuation `v_s` as given, and shows that the acceptable prices
form the interval `[v_s, B₀ − T]`. Here:

(i)   `profit_max`: the enterprise chooses input `x` to maximise `A x − x²/2 − c x` (output price normalised, input
      cost `c < A`). The best input is `x* = A − c` and the best profit is `Π* = (A − c)²/2`; every other input earns
      exactly `(x − x*)²/2` less.
(ii)  `D = g Π*` is the dividend of a tranche share `g ∈ (0, 1]`, derived from the production choice.
(iii) `seller_value`, `fund_value`: the seller values the stream `D, D, …` at its own patience `δ_s ∈ [0, 1)`:
      `Σ δ_sⁿ D = D / (1 − δ_s)`. This is `v_s`, derived. The fund values it at the members' patience `δ_f` the
      same way.
(iv)  `gains_iff`: there are gains from trade (`v_s < v_f`) exactly when the fund is more patient than the seller.
(v)   `nash_price`: the symmetric Nash bargaining price over the prices acceptable to both sides and safe for the
      reserve (`[v_s, min v_f cap]`, `cap = B₀ − T` from 803) is `P* = min ((v_s + v_f)/2) cap`; it maximises the
      Nash product `(P − v_s)(v_f − P)` over that interval.
(vi)  `tranche_from_production`: together. From technology, tranche share and the two patiences, `D`, `v_s`, the
      fund's value and the price are determined, the seller gains, and the fund does not lose.

Not claimed: one representative patience `δ_f` for the fund (with heterogeneous members this is a chosen aggregate);
equal bargaining power; a riskless dividend (production risk and evidence are 804 and Part 4). -/
noncomputable section

namespace TrancheFromProduction

/-- Profit at input `x`. -/
def profit (A c x : ℝ) : ℝ := A * x - x ^ 2 / 2 - c * x

/-- The best profit. -/
def pistar (A c : ℝ) : ℝ := (A - c) ^ 2 / 2

/-- (i) The best input is `A − c`, and every other input loses `(x − x*)²/2`. -/
theorem profit_max (A c x : ℝ) : profit A c x = pistar A c - (x - (A - c)) ^ 2 / 2 ∧
    profit A c (A - c) = pistar A c ∧ profit A c x ≤ pistar A c := by
  unfold profit pistar
  refine ⟨by ring, by ring, by nlinarith [sq_nonneg (x - (A - c))]⟩

/-- (ii) The derived tranche dividend. -/
def D (g A c : ℝ) : ℝ := g * pistar A c

theorem D_pos {g A c : ℝ} (hg : 0 < g) (hAc : c < A) : 0 < D g A c := by
  unfold D pistar
  have : 0 < A - c := by linarith
  positivity

/-- Value of the stream `d, d, …` at patience `δ`. -/
def val (δ d : ℝ) : ℝ := d / (1 - δ)

/-- (iii) The valuation is the discounted sum of the stream. -/
theorem seller_value {δ d : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) : HasSum (fun n : ℕ => δ ^ n * d) (val δ d) := by
  unfold val
  have := (hasSum_geometric_of_lt_one h0 h1).mul_right d
  simpa [div_eq_mul_inv, mul_comm] using this

theorem fund_value {δ d : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) : HasSum (fun n : ℕ => δ ^ n * d) (val δ d) :=
  seller_value h0 h1

/-- (iv) Gains from trade exactly when the fund is more patient. -/
theorem gains_iff {δs δf d : ℝ} (hd : 0 < d) (hs : δs < 1) (hf : δf < 1) : val δs d < val δf d ↔ δs < δf := by
  unfold val
  rw [div_lt_div_iff_of_pos_left hd (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

/-- Nash product. -/
def nash (a b P : ℝ) : ℝ := (P - a) * (b - P)

/-- The bargaining price. -/
def pstar (a b cap : ℝ) : ℝ := min ((a + b) / 2) cap

/-- (v) The capped midpoint maximises the Nash product on `[a, min b cap]`. -/
theorem nash_price {a b cap P : ℝ} (hab : a ≤ b) (hcap : a ≤ cap) (_hP0 : a ≤ P) (hP1 : P ≤ min b cap) :
    a ≤ pstar a b cap ∧ pstar a b cap ≤ min b cap ∧ nash a b P ≤ nash a b (pstar a b cap) := by
  have hPb : P ≤ b := hP1.trans (min_le_left _ _)
  have hPc : P ≤ cap := hP1.trans (min_le_right _ _)
  unfold pstar nash
  refine ⟨le_min (by linarith) hcap, le_min ((min_le_left _ _).trans (by linarith)) (min_le_right _ _), ?_⟩
  rcases le_total ((a + b) / 2) cap with h | h
  · rw [min_eq_left h]
    nlinarith [sq_nonneg (P - (a + b) / 2)]
  · rw [min_eq_right h]
    have h1 : 0 ≤ (a + b) / 2 - cap := by linarith
    have h2 : (a + b) / 2 - cap ≤ (a + b) / 2 - P := by linarith
    nlinarith [mul_le_mul h2 h2 h1 (h1.trans h2)]

/-- (vi) The tranche from production, valuation and bargaining. -/
theorem tranche_from_production {g A c δs δf cap : ℝ} (hg : 0 < g) (hAc : c < A) (hs0 : 0 ≤ δs)
    (hsf : δs < δf) (hf1 : δf < 1) (hcap : val δs (D g A c) ≤ cap) :
    0 < D g A c ∧ (∀ x, profit A c x ≤ pistar A c) ∧
    HasSum (fun n : ℕ => δs ^ n * D g A c) (val δs (D g A c)) ∧
    val δs (D g A c) < val δf (D g A c) ∧
    val δs (D g A c) ≤ pstar (val δs (D g A c)) (val δf (D g A c)) cap ∧
    pstar (val δs (D g A c)) (val δf (D g A c)) cap ≤ min (val δf (D g A c)) cap ∧
    (∀ P, val δs (D g A c) ≤ P → P ≤ min (val δf (D g A c)) cap →
      nash (val δs (D g A c)) (val δf (D g A c)) P
        ≤ nash (val δs (D g A c)) (val δf (D g A c)) (pstar (val δs (D g A c)) (val δf (D g A c)) cap)) := by
  have hD := D_pos hg hAc
  have hlt := (gains_iff hD (hsf.trans hf1) hf1).2 hsf
  have hn := nash_price (P := val δs (D g A c)) hlt.le hcap le_rfl (le_min hlt.le hcap)
  exact ⟨hD, fun x => (profit_max A c x).2.2, seller_value hs0 (hsf.trans hf1), hlt, hn.1, hn.2.1,
    fun P h0 h1 => (nash_price hlt.le hcap h0 h1).2.2⟩

#print axioms TrancheFromProduction.profit_max
#print axioms TrancheFromProduction.D_pos
#print axioms TrancheFromProduction.seller_value
#print axioms TrancheFromProduction.fund_value
#print axioms TrancheFromProduction.gains_iff
#print axioms TrancheFromProduction.nash_price
#print axioms TrancheFromProduction.tranche_from_production

end TrancheFromProduction
