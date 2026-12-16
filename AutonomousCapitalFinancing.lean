/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FinancingClaims
import EscReplacementAndDistribution

/-!
# Autonomous capital financing (Stage 1425)

Roadmap 1417--1466, Milestone 22 (1422--1426), Stage 1425: finance
investment from actual retained production and ownership-based
savings. Stage 1422 derived where a budget goes and Stage 1423 what
replacement requires; this stage derives where the budget can come
from without assuming credit creation, and exactly how large the gap
is when retained production does not cover the plan.

The restricted layer is one period's funds accounting. Output `Y`
must cover operating costs `C` (energy, maintenance, materials),
distributions `D` to owners and investment `I`, leaving a residual.
Self-financing is the residual being non-negative. Ownership-based
savings enter as a supplied saved fraction `s` of distributions
returning as investment funds, so total investable funds are
retained production plus returned savings. New ownership units can
also be issued at a supplied unit value; Stage 1067's arithmetic
that units issued at a stated value recover exactly the amount
raised is used, and the dilution of existing holders is derived.
Interest-bearing debt is not in this layer: the programme's
interest-free constraint means a financing gap must be closed by
retention, saving, issuance or a smaller plan, and the gap is
quantified rather than assumed away.

**Results.**

* `funds_identity`: output is exactly costs plus distributions plus
  investment plus residual; the accounting has no leak.
* `self_financing_iff`: the plan is self-financed exactly when
  investment is at most retained production after costs and
  distributions.
* `investable_funds`: with saved fraction `s` of distributions
  returning, investable funds are `Y - C - (1 - s) * D`, and the
  feasible investment bound rises with `s`
  (`investable_mono_saving`).
* `gap_eq`: the external financing gap of an infeasible plan is
  exactly `I + C + D - Y`, positive exactly when the plan is not
  self-financed.
* `issuance_recovers`: units issued at unit value `v` to raise `I`
  recover exactly `I` (Stage 1067), and existing holders' share
  after issuance is `x / (x + n)`, strictly below one when new units
  are positive (`issuance_dilutes`).
* `no_self_financing_at_a_loss` (NEGATIVE): if output does not cover
  operating costs, no plan with positive investment and
  non-negative distributions is self-financed. Retained production
  cannot finance what production did not retain.
* `distributions_crowd_out_investment` (NEGATIVE, against having
  both in full): at fixed output and costs, every extra unit of
  distribution reduces maximum self-financed investment by exactly
  one unit. Distribution and reproduction compete for the same
  surplus in this accounting.
* `witness_nonvacuous`: stated numbers at which the plan is exactly
  self-financed, and a stated infeasible plan with gap `15`.

**Built on.** Stage 1067 (`FinancingClaims.units_value`,
`nav_total`, `par_trilemma` -- issuance at a stated value, payment
at net asset value, and the par-claims boundary). Stage 1423 in
prose: replacement investment is part of the `I` that must be
financed. Stage 1424 in prose: energy cost is part of `C`.

**Supplied vs derived.**

| Supplied | Derived |
| --- | --- |
| output `Y`, operating costs `C` | residual and the funds identity |
| distributions `D`, planned investment `I` | self-financing condition |
| saved fraction `s` of distributions | investable funds and their bound |
| unit value `v`, existing units `x` | units to issue, recovery, dilution |
| interest-free constraint | exact external gap when infeasible |

**Status: PARTIAL.** One period's financing accounting is proved as
stated. Output, costs and distributions are supplied, not derived
from production and ownership (Milestones 23--25); saving behaviour
is a supplied fraction; there is no intertemporal budget, no risk
and no settlement failure.

**Not claimed.** That retained production in any real system covers
replacement, that owners save at rate `s`, or that issuance at value
`v` would be subscribed.
-/

noncomputable section

namespace AutonomousCapitalFinancing

/-- Residual funds after costs, distributions and investment. -/
def residual (Y C D I : ℝ) : ℝ :=
  Y - C - D - I

/-- Investable funds: retained production plus the saved fraction of
distributions returning as savings. -/
def investable (Y C D s : ℝ) : ℝ :=
  Y - C - (1 - s) * D

/-- The external financing gap of a plan. -/
def gap (Y C D I : ℝ) : ℝ :=
  I + C + D - Y

theorem funds_identity (Y C D I : ℝ) :
    Y = C + D + I + residual Y C D I := by
  unfold residual
  ring

/-- Self-financing is exactly investment within retained
production. -/
theorem self_financing_iff (Y C D I : ℝ) :
    0 ≤ residual Y C D I ↔ I ≤ Y - C - D := by
  unfold residual
  constructor <;> intro h <;> linarith

theorem investable_eq (Y C D s : ℝ) :
    investable Y C D s = (Y - C - D) + s * D := by
  unfold investable
  ring

/-- A higher saved fraction of distributions raises investable
funds. -/
theorem investable_mono_saving {Y C D s s' : ℝ}
    (hD : 0 ≤ D) (hs : s ≤ s') :
    investable Y C D s ≤ investable Y C D s' := by
  rw [investable_eq, investable_eq]
  have h : s * D ≤ s' * D := mul_le_mul_of_nonneg_right hs hD
  linarith

/-- The gap is positive exactly when the plan is not
self-financed, and equals the shortfall. -/
theorem gap_eq (Y C D I : ℝ) :
    gap Y C D I = -residual Y C D I ∧
      (0 < gap Y C D I ↔ ¬ 0 ≤ residual Y C D I) := by
  unfold gap residual
  constructor
  · ring
  · constructor <;> intro h <;> linarith

/-- Units issued at a stated value recover exactly the amount
raised (Stage 1067). -/
theorem issuance_recovers {I v : ℝ} (hv : 0 < v) :
    (I / v) * v = I :=
  FinancingClaims.units_value hv

/-- Existing holders' share after issuing `n` new units against `x`
existing units. -/
def existingShareAfter (x n : ℝ) : ℝ :=
  x / (x + n)

/-- NEGATIVE, dilution: positive issuance strictly reduces existing
holders' share below one. -/
theorem issuance_dilutes {x n : ℝ} (hx : 0 < x) (hn : 0 < n) :
    existingShareAfter x n < 1 := by
  unfold existingShareAfter
  rw [div_lt_one (by linarith)]
  linarith

/-- NEGATIVE: output that does not cover operating costs cannot
self-finance positive investment with non-negative
distributions. -/
theorem no_self_financing_at_a_loss {Y C D I : ℝ}
    (hY : Y ≤ C) (hD : 0 ≤ D) (hI : 0 < I) :
    residual Y C D I < 0 := by
  unfold residual
  linarith

/-- NEGATIVE, against having both in full: maximum self-financed
investment falls one-for-one with distributions. -/
theorem distributions_crowd_out_investment (Y C D d : ℝ) :
    (Y - C - (D + d)) = (Y - C - D) - d := by ring

/-- Non-vacuity: output `100`, costs `40`, distributions `25` and
investment `35` exactly self-finance; investment `50` leaves a gap
of `15`. -/
theorem witness_nonvacuous :
    residual 100 40 25 35 = 0 ∧ gap 100 40 25 50 = 15 ∧
      investable 100 40 25 (1 / 5) = 40 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [residual, gap, investable]


/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `EscReplacementAndDistribution.distributions_only_free`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ {P : Type*} {b : RecognisedReceipts.DatedBook P}
  {lines : ComputeFirmBudgetPath.Budget} {H : Type*} [inst : Fintype H] (α : H → ℝ),
  (∀ (i : H), 0 ≤ α i) →
    ∑ i, α i = 1 →
      ∀ (t : ℕ) (xs : List ℝ),
        0 ≤ lines.distributions t →
          lines.distributions t ≤
              (EscFinancedProject.escBudget b lines).freeCash t - FormationLedgerCore.bufferNeeded xs →
            lines.distributions t ≤ (EscFinancedProject.escBudget b lines).freeCash t ∧
              FormationLedgerCore.CashSafe ((EscFinancedProject.escBudget b lines).freeCash t - lines.distributions t)
                  xs ∧
                ∑ i, α i * lines.distributions t = lines.distributions t ∧ ∀ (i : H), 0 ≤ α i * lines.distributions t :=
  @EscReplacementAndDistribution.distributions_only_free
#print axioms AutonomousCapitalFinancing.headline_bridge

end AutonomousCapitalFinancing

#print axioms AutonomousCapitalFinancing.self_financing_iff
#print axioms AutonomousCapitalFinancing.gap_eq
#print axioms AutonomousCapitalFinancing.no_self_financing_at_a_loss
#print axioms AutonomousCapitalFinancing.witness_nonvacuous
