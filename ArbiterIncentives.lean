import PrimaryCRRAFormation

/-! Stage 418: incentives of whoever decides disputed claims.

Stage 413 proved that a dispute process keeps pool accounting sound for *whatever* the arbiter
decides. This stage asks when the arbiter decides honestly. The arbiter receives a fee `f`
per case. One side can offer a side payment `b ≥ 0` for a wrong ruling. An audit (an appeal)
happens with probability `q ∈ [0, 1]`, and a wrong ruling found by audit forfeits the
arbiter's posted stake `S ≥ 0`. The arbiter is risk-neutral.

Proved:

(i) `flat_fee_corruptible`: with no effective penalty (`q · S = 0`), any positive side
    payment makes a wrong ruling strictly better: a fee alone gives no incentive;
(ii) `honest_iff`: honesty is weakly optimal iff `b ≤ q · S`;
(iii) `contingent_fee_bias`: a fee paid only when the arbiter rules one way acts exactly like a
      side payment of size `f`: with no side payment, honesty requires `f ≤ q · S`. A flat
      fee has no such effect;
(iv) `stake_audit_tradeoff`: to deter side payments up to `B > 0`, the least audit probability
     is `B / S`, which falls as the stake rises;
(v) example: `B = 10`, `S = 100` gives `q = 1/10`; doubling the stake halves it.

Not proved: that audits find wrong rulings (it is assumed audit is accurate), collusion
between the arbiter and the auditor, risk-averse arbiters, or that stakes of this size can
be posted in practice. -/
noncomputable section

namespace ArbiterIncentives

/-- Expected payoff from an honest ruling, and from a wrong ruling for side payment `b`. -/
def honest (f : ℝ) : ℝ := f
def wrong (f b q S : ℝ) : ℝ := f + b - q * S

theorem flat_fee_corruptible {f b q S : ℝ} (hpen : q * S = 0) (hb : 0 < b) :
    honest f < wrong f b q S := by
  unfold honest wrong; rw [hpen]; linarith

theorem honest_iff (f b q S : ℝ) : wrong f b q S ≤ honest f ↔ b ≤ q * S := by
  unfold honest wrong; constructor <;> intro h <;> linarith

/-- With a fee paid only on one ruling, a wrong ruling in that direction earns the fee, the
honest ruling in the other direction does not. -/
def contingentHonest : ℝ := 0
def contingentWrong (f q S : ℝ) : ℝ := f - q * S

theorem contingent_fee_bias (f q S : ℝ) :
    contingentWrong f q S ≤ contingentHonest ↔ f ≤ q * S := by
  unfold contingentHonest contingentWrong; constructor <;> intro h <;> linarith

/-- A flat fee gives the same payoff to both rulings when there is no side payment. -/
theorem flat_fee_neutral (f q S : ℝ) (hpen : 0 ≤ q * S) : wrong f 0 q S ≤ honest f := by
  unfold wrong honest; linarith

/-- Least deterring audit probability. -/
def minAudit (B S : ℝ) : ℝ := B / S

theorem minAudit_deters {B S : ℝ} (hS : 0 < S) {b : ℝ} (hb : b ≤ B) (f : ℝ) :
    wrong f b (minAudit B S) S ≤ honest f := by
  rw [honest_iff, minAudit, div_mul_cancel₀ B hS.ne']
  exact hb

theorem minAudit_least {B S q : ℝ} (hS : 0 < S)
    (h : ∀ f, wrong f B q S ≤ honest f) : minAudit B S ≤ q := by
  have := (honest_iff 0 B q S).mp (h 0)
  rw [minAudit, div_le_iff₀ hS]
  exact this

theorem stake_audit_tradeoff {B S₁ S₂ : ℝ} (hB : 0 ≤ B) (h1 : 0 < S₁) (h12 : S₁ ≤ S₂) :
    minAudit B S₂ ≤ minAudit B S₁ :=
  div_le_div_of_nonneg_left hB h1 h12

theorem example_audit : minAudit 10 100 = 1 / 10 := by norm_num [minAudit]

theorem example_double : minAudit 10 200 = minAudit 10 100 / 2 := by norm_num [minAudit]


/-- Non-vacuity witness for `minAudit_deters` and `minAudit_least`
with maximum bribe `B = 10` and stake `S = 100`: the minimal audit
probability is `1 / 10`, it deters every bribe `b ≤ 10` at every fee
`f`, and no smaller audit probability deters the maximal bribe. -/
theorem witness_minAudit_deters :
    minAudit 10 100 = 1 / 10 ∧
    (∀ b : ℝ, b ≤ 10 → ∀ f : ℝ,
      wrong f b (minAudit 10 100) 100 ≤ honest f) ∧
    (∀ q : ℝ, (∀ f : ℝ, wrong f 10 q 100 ≤ honest f) → 1 / 10 ≤ q) := by
  refine ⟨example_audit, fun b hb f =>
    minAudit_deters (by norm_num) hb f, fun q hq => ?_⟩
  have h := minAudit_least (B := (10 : ℝ)) (S := (100 : ℝ)) (q := q)
    (by norm_num) hq
  rwa [example_audit] at h

/-- NEGATIVE for `minAudit_deters`, dropping the named hypothesis
`hb : b ≤ B`. Same `B = 10`, `S = 100` and audit probability
`minAudit 10 100 = 1 / 10`, but bribe `b = 20` at fee `f = 0`: the
wrong ruling pays `20 - (1 / 10) * 100 = 10 > 0`, so deterrence
fails. The audit probability is calibrated to the bribe bound. -/
theorem minAudit_deters_NEGATIVE :
    ¬ ((20 : ℝ) ≤ 10) ∧
    ¬ wrong 0 20 (minAudit 10 100) 100 ≤ honest 0 := by
  norm_num [wrong, honest, minAudit]
end ArbiterIncentives

#print axioms ArbiterIncentives.flat_fee_corruptible
#print axioms ArbiterIncentives.honest_iff
#print axioms ArbiterIncentives.contingent_fee_bias
#print axioms ArbiterIncentives.flat_fee_neutral
#print axioms ArbiterIncentives.minAudit_deters
#print axioms ArbiterIncentives.minAudit_least
#print axioms ArbiterIncentives.stake_audit_tradeoff
#print axioms ArbiterIncentives.example_audit
#print axioms ArbiterIncentives.example_double
#print axioms ArbiterIncentives.witness_minAudit_deters
#print axioms ArbiterIncentives.minAudit_deters_NEGATIVE
