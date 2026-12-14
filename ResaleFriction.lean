import ResaleMarket

/-! Stage 710 (draft): a resale market for installed units WITH frictions (701's open item).

701: without frictions an installed unit trades at the new-unit price and resale is outcome-neutral. Here a seller
of an installed unit receives only `(1 − f)` of the price (`0 ≤ f < 1`: a transaction cost, a bid–ask spread, or
a fire-sale discount), while a buyer pays the full price. Installed and new units still pay the same per unit.

(i)   `churn_cost`: selling `x` installed units and buying `x` new ones at `p_inst = p_new = q` leaves state wealth
      unchanged (701 `seller_neutral`) but costs `f q x` of budget. `churn_strict`: strictly, when
      `f, q, x > 0`. With frictions, resale is NOT outcome-neutral, and a household never sells and rebuys.
(ii)  `band_iff`: a holder whose marginal value of one more unit of the project is `r` gains nothing at the
      margin from ANY trade (buy at `q`, or sell at `(1 − f) q`) if and only if `(1 − f) q ≤ r ≤ q`.
      This is an inaction band: holders whose valuation lies in the band neither buy nor sell installed units.
(iii) `band_collapse`: at `f = 0` the band is the single point `r = q`, which is 701's no-arbitrage equality.
      `band_wide`: for `f > 0`, `q > 0` the band has width `f q > 0`.

Consequence for the loops: along any path on which every holder's marginal value of each project stays in its
band, no installed unit is sold, and the paths of 678–702 (no resale) are the paths with a frictional resale
market. When a valuation drops below `(1 − f) q` (e.g. after bad news about a project), the holder sells at a
discount and bears the loss `f q` per unit; this is outside the no-resale loops.
Not claimed: the general-equilibrium determination of the resale price when sellers' valuations leave the band
(a second clearing condition, not proved); lemons (privately known unit quality), where installed and new units
are no longer the same asset.
Status: PROVED (REPL-checked 2026-12-01, no sorry). -/
noncomputable section
open scoped BigOperators

namespace ResaleFriction
open OverlapUniqueness ResaleMarket

variable {Sx J : Type*} [Fintype Sx] [Fintype J]

/-- Net cash paid to sell `x` units of `j` at `(1 − f) q_j` and buy `x` units of `k` at `q_k`. -/
def cashOut (q : J → ℝ) (f : ℝ) (j k : J) (x : ℝ) : ℝ := q k * x - (1 - f) * q j * x

omit [Fintype Sx] in
/-- (i) Churning keeps state wealth and costs `f q x`. -/
theorem churn_cost [DecidableEq J] {R : Sx → J → ℝ} {q u : J → ℝ} {j k : J}
    (hjk : ∀ s, R s j = R s k) (hq : q j = q k) (f x : ℝ) :
    (∀ s, W R (swap u j k x) s = W R u s) ∧ cashOut q f j k x = f * q j * x := by
  refine ⟨(seller_neutral hjk hq x).1, ?_⟩
  unfold cashOut; rw [← hq]; ring

omit [Fintype J] in
/-- (i) The cost is strictly positive. -/
theorem churn_strict {q : J → ℝ} {f x : ℝ} {j k : J} (hq : q j = q k) (hf : 0 < f) (hq0 : 0 < q j)
    (hx : 0 < x) : 0 < cashOut q f j k x := by
  unfold cashOut; rw [← hq]
  have : q j * x - (1 - f) * q j * x = f * q j * x := by ring
  rw [this]; positivity

/-- Marginal gain of a trade of size `x` (buy if `x ≥ 0`, sell if `x < 0`) at marginal value `r`. -/
def gain (r q f x : ℝ) : ℝ := r * x - (if 0 ≤ x then q * x else (1 - f) * q * x)

/-- (ii) The inaction band. -/
theorem band_iff {r q f : ℝ} : (∀ x, gain r q f x ≤ 0) ↔ (1 - f) * q ≤ r ∧ r ≤ q := by
  constructor
  · intro h
    have h1 := h 1
    have h2 := h (-1)
    unfold gain at h1 h2
    rw [ite_eq_left zero_le_one] at h1
    rw [ite_eq_right (by norm_num)] at h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ x
    unfold gain
    split_ifs with hx
    · nlinarith
    · push Not at hx; nlinarith

/-- (iii) Without frictions the band is the no-arbitrage point of 701. -/
theorem band_collapse {r q : ℝ} : (∀ x, gain r q 0 x ≤ 0) ↔ r = q := by
  rw [band_iff, sub_zero, one_mul]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- (iii) With frictions the band has positive width. -/
theorem band_wide {q f : ℝ} (hf : 0 < f) (hq : 0 < q) : (1 - f) * q < q ∧ q - (1 - f) * q = f * q :=
  ⟨by nlinarith, by ring⟩

end ResaleFriction

end

#print axioms ResaleFriction.churn_cost
#print axioms ResaleFriction.band_iff
#print axioms ResaleFriction.band_collapse
