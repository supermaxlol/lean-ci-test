import ShareConvergence
import UncertainExample

/-! Stage 436 (draft): multi-period stochastic ownership example with alternative rules.

The stage-423/434 economy has 3 households, and the largest farm holder starts with share 1/2.
Over two dates the shock is Good (reinvestment issuance γ = 1) or Bad (γ = 1/2). Each of the
four paths GG, GB, BG, BB is evaluated exactly under three rules (stage 435 share law):
`lam = 0` (new units split equally), `lam = 1/2` (mixed) and `lam = 1` (pure pro rata).

| path | lam = 0 | lam = 1/2 | lam = 1 |   entrant (share 0): lam = 0, 1/2, 1 |
| GG   | 3/8     | 41/96     | 1/2     |   1/4, 7/48, 0                       |
| GB   | 7/18    | 7/16      | 1/2     |   2/9, 1/8, 0                        |
| BG   | 7/18    | 7/16      | 1/2     |   2/9, 1/8, 0                        |
| BB   | 11/27   | 97/216    | 1/2     |   5/27, 11/108, 0                    |

So: pure pro rata freezes concentration on every path and excludes a zero holder forever;
any `lam < 1` lowers concentration toward 1/3 on every path, faster after good years; and
GB and BG agree (order of shocks does not matter here). In every period and on every path,
shares sum to 1 (`ShareConvergence.step_sum`). Payout and loss accounting on the same paths is
stage 434. The numbers are a fixture, not data. -/
noncomputable section

namespace StochasticOwnership
open ShareConvergence

def gam (good : Bool) : ℝ := if good then 1 else 1 / 2

/-- Share after two dates with shocks `a` then `b`. -/
def two (lam x0 : ℝ) (a b : Bool) : ℝ := step (gam b) lam 3 (step (gam a) lam 3 x0)

theorem equal_rule :
    two 0 (1/2) true true = 3/8 ∧ two 0 (1/2) true false = 7/18 ∧
    two 0 (1/2) false true = 7/18 ∧ two 0 (1/2) false false = 11/27 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [two, step, gam]

theorem mixed_rule :
    two (1/2) (1/2) true true = 41/96 ∧ two (1/2) (1/2) true false = 7/16 ∧
    two (1/2) (1/2) false true = 7/16 ∧ two (1/2) (1/2) false false = 97/216 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [two, step, gam]

theorem pro_rata_rule (a b : Bool) : two 1 (1/2) a b = 1/2 ∧ two 1 0 a b = 0 := by
  cases a <;> cases b <;> refine ⟨?_, ?_⟩ <;> norm_num [two, step, gam]

theorem entrant :
    two 0 0 true true = 1/4 ∧ two 0 0 true false = 2/9 ∧
    two 0 0 false true = 2/9 ∧ two 0 0 false false = 5/27 ∧
    two (1/2) 0 true true = 7/48 ∧ two (1/2) 0 true false = 1/8 ∧
    two (1/2) 0 false true = 1/8 ∧ two (1/2) 0 false false = 11/108 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [two, step, gam]

/-- On every path, any rule with `lam < 1` lowers the top share below its pro-rata level. -/
theorem deconcentrates (a b : Bool) :
    two 0 (1/2) a b < two 1 (1/2) a b ∧ two (1/2) (1/2) a b < two 1 (1/2) a b := by
  cases a <;> cases b <;> refine ⟨?_, ?_⟩ <;> norm_num [two, step, gam]

end StochasticOwnership

#print axioms StochasticOwnership.equal_rule
#print axioms StochasticOwnership.mixed_rule
#print axioms StochasticOwnership.pro_rata_rule
#print axioms StochasticOwnership.entrant
#print axioms StochasticOwnership.deconcentrates
