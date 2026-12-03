import Mathlib

/-! Stage 717 (draft): the resale price when valuations leave the inaction band (710's open item).

710 left open how the resale price of installed units is set when some holders sell (valuations below
`(1 − f) q`). Two facts settle it.

(i)   `law_one_price`: a buyer who minimises the cost of a given number of units, and buys from both channels (new
      units at `q`, installed units at `pI`), pays the same price in both: `pI = q`. If `pI < q` the buyer would
      shift volume to installed units, and if `pI > q` to new units. So whenever new units are produced and
      installed units are bought, the resale price equals the new-unit price (701's equality, now derived).
(ii)  `clearing_exists`: when no new units are produced, the resale market clears on its own. If excess demand for
      installed units `E` is continuous on `[0, q]`, nonnegative at `0` and nonpositive at `q`, a clearing price
      `pI ∈ [0, q]` exists (intermediate value theorem).
(iii) `clearing_unique`: if excess demand strictly falls in the price, the clearing price is unique.

Not claimed: derivation of `E` from households' problems (its continuity and boundary signs are assumed, as for
701's market); frictions on the buyer side.
Status: PROVED ON PAPER, Lean draft not yet compiled. 
Update 2026-12-02: closed by later stages: continuity of excess demand; boundary signs (727, 734).
-/
noncomputable section
open Set

namespace ResalePrice

/-- (i) Cost minimisation across two channels equalises prices when both are used. -/
theorem law_one_price {q pI xN xI : ℝ} (hN : 0 < xN) (hI : 0 < xI)
    (hmin : ∀ yN yI : ℝ, 0 ≤ yN → 0 ≤ yI → yN + yI = xN + xI → q * xN + pI * xI ≤ q * yN + pI * yI) :
    pI = q := by
  rcases lt_trichotomy pI q with h | h | h
  · -- shift all new-unit volume to installed units
    have := hmin 0 (xN + xI) le_rfl (by linarith) (by ring)
    nlinarith
  · exact h
  · have := hmin (xN + xI) 0 (by linarith) le_rfl (by ring)
    nlinarith

/-- (ii) A clearing resale price exists in `[0, q]`. -/
theorem clearing_exists {E : ℝ → ℝ} {q : ℝ} (hq : 0 ≤ q) (hE : ContinuousOn E (Icc 0 q))
    (h0 : 0 ≤ E 0) (hq' : E q ≤ 0) : ∃ p ∈ Icc 0 q, E p = 0 := by
  have := intermediate_value_Icc' hq hE
  exact this ⟨hq', h0⟩

/-- (iii) Strictly falling excess demand gives a unique clearing price. -/
theorem clearing_unique {E : ℝ → ℝ} {q : ℝ} (hanti : StrictAntiOn E (Icc 0 q)) {p p' : ℝ}
    (hp : p ∈ Icc 0 q) (hp' : p' ∈ Icc 0 q) (h : E p = 0) (h' : E p' = 0) : p = p' :=
  hanti.injOn hp hp' (h.trans h'.symm)

end ResalePrice

end

#print axioms ResalePrice.law_one_price
#print axioms ResalePrice.clearing_exists
#print axioms ResalePrice.clearing_unique
