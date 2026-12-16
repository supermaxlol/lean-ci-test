/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import StochasticOptimal
import OwnerSavingPath

/-!
# Markov Stage 1118 join (Stage 1698)

Separate draft in `drafts-1667-closure/` (M49 stochastic+institutions /
M50 capstone, Stages 1697--1716); not integrated into the formal
library and not published. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no separate draft. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `markov1118_joint_PARTIAL` joins Stage 1118 `bellman_eq` and `policy_attains`: saving `αβ` attains the Bellman value at every state/capital and its expected utility converges to `V`. Full depreciation and log utility are load-bearing; partial depreciation is Stage 1699, not this file.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Constant supplied share cannot agree with the owner rule at two capital-output ratios (Stage 1117 contrapositive), so the Markov `αβ` rule is not a constant-share rule off stationarity.

**Non-vacuity.** Concrete `α = β = 1/2`, `αβ = 1/4`.

**Status: PARTIAL (COMPOSE). Markov/full-depreciation/log join proved; no partial-depreciation or joint-tuple identification claimed.**
-/

namespace Markov1118Joint

/-- **Headline (COMPOSE, PARTIAL).** Bellman attainment at every
state/capital and convergence of the `αβ` policy value to `V`. -/
theorem markov1118_joint_PARTIAL
    {S : Type*} [Fintype S] {P : S → S → ℝ} {Z : S → ℝ}
    {α β : ℝ} {B : S → ℝ}
    (hP : StochasticEconomy.Stochastic P) (hZ : ∀ s, 0 < Z s)
    (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hB : StochasticOptimal.TB P Z α β B = B) :
    (∀ s k, 0 < k →
      Real.log ((1 - α * β) * StochasticOptimal.Yo Z α s k)
        + β * StochasticEconomy.expect P
            (fun s' => StochasticOptimal.V α β B s'
              (α * β * StochasticOptimal.Yo Z α s k)) s
        = StochasticOptimal.V α β B s k) ∧
    ∀ s0 k0, 0 < k0 →
      Filter.Tendsto
        (fun n => StochasticOptimal.val P Z α β
          (StochasticOptimal.pol α β) (fun _ _ => 0) n [] s0 k0)
        Filter.atTop (nhds (StochasticOptimal.V α β B s0 k0)) :=
  ⟨fun _s _k hk => StochasticOptimal.bellman_eq hP hZ hα hα1 hβ hβ1 hB hk,
   fun s0 _k0 hk0 =>
     (StochasticOptimal.policy_attains hP hZ hα hα1 hβ hβ1 hB s0 hk0).2⟩

theorem constant_share_not_owner_rule_NEGATIVE
    {α s β δ K1 Y1 r1 K2 Y2 r2 : ℝ} (hβ1 : β < 1) (hδ1 : δ < 1)
    (hY1 : 0 < Y1) (hY2 : 0 < Y2) (h1 : r1 * K1 = α * Y1)
    (h2 : r2 * K2 = α * Y2) (hne : K1 / Y1 ≠ K2 / Y2) :
    ¬ (s * Y1 + (1 - δ) * K1 = β * (1 - δ + r1) * K1 ∧
      s * Y2 + (1 - δ) * K2 = β * (1 - δ + r2) * K2) := by
  rintro ⟨e1, e2⟩
  exact hne (OwnerSavingPath.constant_share_negative hβ1 hδ1 hY1 hY2
    h1 h2 e1 e2)

theorem witness_concrete :
    ∃ α β : ℝ, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ α * β = 1 / 4 := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

end Markov1118Joint

#print axioms Markov1118Joint.markov1118_joint_PARTIAL
#print axioms Markov1118Joint.constant_share_not_owner_rule_NEGATIVE
#print axioms Markov1118Joint.witness_concrete
