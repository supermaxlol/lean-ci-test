/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import MarkovShocks
import KnifeDichotomy
import BirkhoffNonErgodic
import ErgodicShares

/-!
# Stochastic stability and its failure boundaries (Stage 1049)

Where the stochastic results stop holding.

* `ratio_vanishes`: with no contributions, a holder whose return factor `g k` is below another's
  `g h` sees its holding ratio `x k / x h` fall to zero.
* `flip_boundary` (NEGATIVE): the two-state law with `p = q = 1` never converges (Stage 1041).
* `knife_edge_1049` (Stage 630's `dichotomy`): a zero-mean random walk returns near its start
  infinitely often almost surely, and only then. Equal long-run returns are a knife edge.
* `nonergodic_1049` (Stage 625's `shares_nonergodic`): without ergodicity, long-run shares depend
  on the path, and each outcome can have positive probability.
* `ergodic_takeover_1049` (Stage 638's `share_one_ae`): without contributions, the type with the
  largest long-run log return takes everything almost surely.

**Status.** PROVED for the statements above. They mark the boundary: stability results need
contributions (the floor of Stages 607 and 1013), ergodicity and a chain that does not flip.

**Not claimed here.** Stability for general dynamic stochastic economies with production. Global
stability is not assumed anywhere.
-/

namespace StochasticBoundaries

theorem ratio_vanishes {gk gh xk xh : ℝ} (hk : 0 ≤ gk) (hlt : gk < gh) :
    Filter.Tendsto (fun n : ℕ => (gk ^ n * xk) / (gh ^ n * xh)) Filter.atTop
      (nhds 0) := by
  have hgh : 0 < gh := lt_of_le_of_lt hk hlt
  have hr : |gk / gh| < 1 := by
    rw [abs_of_nonneg (div_nonneg hk hgh.le), div_lt_one hgh]; exact hlt
  have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).mul_const (xk / xh)
  rw [zero_mul] at h
  refine h.congr fun n => ?_
  rw [div_pow]
  rcases eq_or_ne xh 0 with hx | hx
  · simp [hx]
  · field_simp

theorem flip_boundary {x : ℝ} (hx : x ≠ 1 / 2) :
    ¬ ∃ L, Filter.Tendsto (fun n => (MarkovShocks.step 1 1)^[n] x) Filter.atTop (nhds L) :=
  MarkovShocks.no_convergence_flip hx

/-- Stage 630: the knife-edge dichotomy. -/
alias knife_edge_1049 := KnifeDichotomy.dichotomy
/-- Stage 625: non-ergodic returns, path-dependent shares. -/
alias nonergodic_1049 := BirkhoffNonErgodic.shares_nonergodic
/-- Stage 638: ergodic returns without contributions, one type takes all. -/
alias ergodic_takeover_1049 := ErgodicShares.share_one_ae

end StochasticBoundaries

#print axioms StochasticBoundaries.ratio_vanishes
#print axioms StochasticBoundaries.flip_boundary
#print axioms StochasticBoundaries.knife_edge_1049
#print axioms StochasticBoundaries.nonergodic_1049
#print axioms StochasticBoundaries.ergodic_takeover_1049
