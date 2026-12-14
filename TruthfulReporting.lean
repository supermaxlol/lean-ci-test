/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import StakeSlash
import ChallengeRound
import CoalitionChallenge

/-!
# Conditions for truthful reporting (Stage 1052)

* `quadratic_proper`: an attester who believes an event has probability `p` and is paid by the
  quadratic score maximises its expected payment by reporting `p`; the loss from reporting `q`
  is exactly `(q - p)^2`. Honest probability reports are optimal without any outside check.
* `slash_truthful`: with a challenge found with probability `c` and a stake `S` slashed, a
  bribe `b` for a false report is not worth taking when `b ≤ c S`.

Built on earlier stages: Stage 541's `truthful_equilibrium` (`truthful_541`), Stage 549's
`truth_dominant` (`challenge_549`) and Stage 553's `coalition_proof` (`coalition_553`).

**Not claimed here.** That attesters know the truth. Truthful means reporting what one believes.
-/

namespace TruthfulReporting

/-- Expected quadratic score of reporting `q` when the belief is `p`. -/
def score (p q : ℝ) : ℝ := -(p * (1 - q) ^ 2 + (1 - p) * q ^ 2)

theorem quadratic_proper (p q : ℝ) : score p p - score p q = (q - p) ^ 2 := by
  unfold score; ring

theorem quadratic_best (p q : ℝ) : score p q ≤ score p p := by
  nlinarith [quadratic_proper p q, sq_nonneg (q - p)]

theorem slash_truthful {b c S : ℝ} (h : b ≤ c * S) : b - c * S ≤ 0 := by linarith

/-- Stage 541: truthful reporting is an equilibrium under stake slashing. -/
alias truthful_541 := StakeSlash.truthful_equilibrium
/-- Stage 549: with a challenge round, the truth is dominant. -/
alias challenge_549 := ChallengeRound.truth_dominant
/-- Stage 553: the challenge round is coalition proof. -/
alias coalition_553 := CoalitionChallenge.coalition_proof

end TruthfulReporting

#print axioms TruthfulReporting.quadratic_proper
#print axioms TruthfulReporting.quadratic_best
#print axioms TruthfulReporting.slash_truthful
#print axioms TruthfulReporting.truthful_541
#print axioms TruthfulReporting.challenge_549
#print axioms TruthfulReporting.coalition_553
