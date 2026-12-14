import OverlapUniqueness

/-! Stage 701 (draft): a resale market for installed units (678's open item).

In 678–691 installed holdings move only by purchase and depreciation; no one can sell an installed unit. Here an
installed unit of project `j` (after depreciation) is offered for sale alongside new units, at its own price `p_j`.
An installed unit and a new unit of `j` pay the same per-unit amount in every state (678: `netT s j` per unit,
whatever its vintage), so the two are perfect substitutes.

(i)   `resv_same`: two assets with the same payoff column have the same reservation price for every household.
(ii)  `held_le`: an asset a household holds positively is priced no higher than any perfect substitute;
      `resale_price`: a household holding a positive amount of both faces equal prices.
(iii) `resale_eq`: if each of the two is held positively by SOME household, `p_j = q_j`. No-arbitrage: the
      resale price of an installed unit equals the price of a new unit, per unit of remaining capacity.
(iv)  `seller_neutral`: at `p_j = q_j` a seller of `x` installed units who buys `x` new units ends with the same
      wealth in every state and the same budget. Trading installed units changes no household's outcome, so the
      loops of 678–702 (no resale) give the same paths as the loops with a resale market at the no-arbitrage price.

Not claimed: a resale market with frictions (a bid–ask spread, a lemons discount for privately known unit quality),
where (iii) fails; installed units of a different productivity than new ones (then they are different assets and
(iii) does not apply); a general-equilibrium existence proof with the installed stock as a SECOND traded asset
(the market-clearing condition then involves the inherited stock; by (iv) it is redundant at `p = q`, but this is
argued on paper, not proved in Lean).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators

namespace ResaleMarket
open OverlapUniqueness

variable {Sx J : Type*} [Fintype Sx] [Fintype J]

/-- (i) Same payoff column, same reservation price. -/
theorem resv_same {π : Sx → ℝ} {R : Sx → J → ℝ} {S : ℝ} {u : J → ℝ} {j k : J}
    (hjk : ∀ s, R s j = R s k) : resv π R S u j = resv π R S u k := by
  unfold resv; simp only [hjk]

/-- (ii) A household holding an asset positively prices it no higher than any perfect substitute. -/
theorem held_le {π : Sx → ℝ} {R : Sx → J → ℝ} {S : ℝ} {q u : J → ℝ} {j k : J}
    (hk : Kelly π R S q u) (hjk : ∀ s, R s j = R s k) (hj : 0 < u j) : q j ≤ q k := by
  rw [← hk.foc_eq j hj, resv_same hjk]
  exact hk.foc_le k

/-- (ii) Holding both positively forces equal prices. -/
theorem resale_price {π : Sx → ℝ} {R : Sx → J → ℝ} {S : ℝ} {q u : J → ℝ} {j k : J}
    (hk : Kelly π R S q u) (hjk : ∀ s, R s j = R s k) (hj : 0 < u j) (hk' : 0 < u k) : q j = q k :=
  le_antisymm (held_le hk hjk hj) (held_le hk (fun s => (hjk s).symm) hk')

/-- (iii) No-arbitrage: if each is held by some household, the prices are equal. -/
theorem resale_eq {Hh : Type*} {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} {q : J → ℝ}
    {u : Hh → J → ℝ} (hK : ∀ h, Kelly (π h) R (S h) q (u h)) {j k : J} (hjk : ∀ s, R s j = R s k)
    {h1 h2 : Hh} (hj : 0 < u h1 j) (hk : 0 < u h2 k) : q j = q k :=
  le_antisymm (held_le (hK h1) hjk hj) (held_le (hK h2) (fun s => (hjk s).symm) hk)

/-- Swap `x` units of `j` for `x` units of `k`. -/
def swap [DecidableEq J] (u : J → ℝ) (j k : J) (x : ℝ) : J → ℝ :=
  fun i => u i - (if i = j then x else 0) + (if i = k then x else 0)

omit [Fintype Sx] in
/-- (iv) At equal prices, swapping perfect substitutes leaves wealth and spending unchanged. -/
theorem seller_neutral [DecidableEq J] {R : Sx → J → ℝ} {q u : J → ℝ} {j k : J}
    (hjk : ∀ s, R s j = R s k) (hq : q j = q k) (x : ℝ) :
    (∀ s, W R (swap u j k x) s = W R u s) ∧ ∑ i, q i * swap u j k x i = ∑ i, q i * u i := by
  constructor
  · intro s
    unfold W swap
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hjk s]
    ring
  · unfold swap
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hq]
    ring

end ResaleMarket

end

#print axioms ResaleMarket.resale_eq
#print axioms ResaleMarket.seller_neutral
