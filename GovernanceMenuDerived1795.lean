/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import BindingPriceSamePath1794

/-!
# Governance menu derived from tuple incomes (Stage 1795)

Status: PARTIAL. Menu is feasible retained rate `r ∈ [0,1]`.
Payoff is derived from same-path tuple income: wage plus
current dividend share `(1-r) m_i` plus patience-valued
retained claim `beta_i r m_i`. Ballot weights are derived
shares. Ballot-weighted payoff is affine decreasing in `r`
whenever some holder has `beta_i < 1` and positive income, so
menu selection is `r = 0`, not supplied retained rate. Exact
obstruction: positive retained rate is not selected by this
one-period menu valuation unless retained claim receives a
future capital/dividend return above patience discount, which
is the missing derivation. Classification: missing return
identification, not supplied menu/payoff. Not claimed:
multiperiod voting equilibrium, floor menu, contestability.
NEGATIVE: dropping `beta ≤ 1`, selection flips to `r = 1`.
-/

namespace GovernanceMenuDerived1795

open DatedJointExistence

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
  [Nonempty I]

/-- Derived menu payoff at retained rate `r`, from tuple
income `m i`, wage and patience. -/
def menuPayoff (par : Primitives I κ J) (z : JointState I κ J)
    (r : ℝ) (i : I) : ℝ :=
  z.w + (1 - r) * z.m i + par.β i * r * z.m i

omit [Nonempty I] in
/-- Ballot-weighted menu payoff slope is nonpositive under
patience at most one and nonnegative incomes. -/
theorem ballot_payoff_antitone (par : Primitives I κ J)
    {z : JointState I κ J} (hz : StateLegs par z)
    (hbeta1 : ∀ i, par.β i ≤ 1)
    (hm : ∀ i, 0 ≤ z.m i)
    {r r' : ℝ} (hr : r ≤ r') :
    (∑ i, z.ballot i * menuPayoff par z r' i)
      ≤ ∑ i, z.ballot i * menuPayoff par z r i := by
  apply Finset.sum_le_sum
  intro i _
  have hballot : 0 ≤ z.ballot i := by
    rw [hz.2.2.2.1]; exact (hz.2.1 i).le
  apply mul_le_mul_of_nonneg_left _ hballot
  unfold menuPayoff
  have hcoef : 0 ≤ (1 - par.β i) * z.m i :=
    mul_nonneg (by linarith [hbeta1 i]) (hm i)
  nlinarith [mul_le_mul_of_nonneg_left hr hcoef]

/-- **Headline PARTIAL.** Same dated path: ballot-weighted
menu payoff maximised at retained rate zero every date, under
patience at most one. Supplied positive retained rate is
therefore not menu-selected in this valuation. -/
theorem governance_menu_same_path_PARTIAL
    (par : Primitives I κ J)
    (hbeta : ∀ i, 0 < par.β i) (hbeta1 : ∀ i, par.β i ≤ 1)
    (hA : 0 < par.A) (hα : 0 < par.α) (hα1 : par.α < 1)
    (hδ : par.δ ≤ 1) (hK0 : 0 < par.K0)
    (hx0 : ∀ i, 0 < par.x0 i) (hx0sum : (∑ i, par.x0 i) = 1)
    (hLbar : 0 < par.Lbar) :
    ∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      ∀ t r, 0 ≤ r → r ≤ 1 →
        (∑ i, (z t).ballot i * menuPayoff par (z t) r i)
          ≤ ∑ i, (z t).ballot i * menuPayoff par (z t) 0 i := by
  obtain ⟨z, hz, -⟩ :=
    GovernanceSamePath.governance_same_path_PARTIAL par hbeta hA hα
      hα1 hδ hK0 hx0 hx0sum hLbar
  refine ⟨z, hz, fun t r hr0 _hr1 => ?_⟩
  have hlegs := hz.1 t
  have hm : ∀ i, 0 ≤ (z t).m i := by
    intro i
    rw [hlegs.2.2.2.2.2.2.1 i]
    unfold dividendPool
    exact mul_nonneg (hlegs.2.1 i).le
      (mul_nonneg hα.le (mul_pos hA hlegs.1).le)
  exact ballot_payoff_antitone par hlegs hbeta1 hm hr0

/-- **Witness.** Headline applied; witness retained rate
`1/4` payoff no above zero-rate payoff at date zero. -/
theorem witness_concrete :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z ∧
      (∑ i, (z 0).ballot i
          * menuPayoff witnessPar (z 0) (1 / 4) i)
        ≤ ∑ i, (z 0).ballot i * menuPayoff witnessPar (z 0) 0 i := by
  obtain ⟨z, hz, h⟩ := governance_menu_same_path_PARTIAL witnessPar
    (fun _ => by norm_num [witnessPar])
    (fun _ => by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar])
    (fun _ => by norm_num [witnessPar])
    (by simp [witnessPar]) (by norm_num [witnessPar])
  exact ⟨z, hz, h 0 (1 / 4) (by norm_num) (by norm_num)⟩

/-- **NEGATIVE.** Dropping patience at most one: at `beta = 2`,
menu payoff increases in retained rate, zero is not selected,
same payoff model. -/
theorem beta_above_one_NEGATIVE :
    ¬ menuPayoff { witnessPar with β := fun _ => 2 }
        (stateOf { witnessPar with β := fun _ => 2 }
          (1, fun _ => 1)) 1 0
      ≤ menuPayoff { witnessPar with β := fun _ => 2 }
        (stateOf { witnessPar with β := fun _ => 2 }
          (1, fun _ => 1)) 0 0 := by
  norm_num [menuPayoff, stateOf, dividendPool, witnessPar]

end GovernanceMenuDerived1795

#print axioms GovernanceMenuDerived1795.ballot_payoff_antitone
#print axioms
  GovernanceMenuDerived1795.governance_menu_same_path_PARTIAL
#print axioms GovernanceMenuDerived1795.witness_concrete
#print axioms GovernanceMenuDerived1795.beta_above_one_NEGATIVE
