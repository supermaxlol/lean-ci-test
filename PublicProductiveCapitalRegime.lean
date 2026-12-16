/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDistribution
import PublicGoodsAndCollectiveInvestment

/-!
# Public productive capital regime (Stage 1449)

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy),
Milestone 27 (1447--1451), alternative institutional distribution systems, Stage 1449: `PublicProductiveCapitalRegime`. This is a separate
draft for that roadmap; it is not integrated into the formal library
and it does not claim the neighbouring draft stages 1417--1446, which
are cited in prose only where named.

Autonomous productive infrastructure is held by a public trust.
Gross surplus `Y` first pays administration `a`, a maintenance and
replacement reserve `r`, and any leakage `l` between collection and
distribution; the remainder is paid as an equal transfer to `n`
citizens. This makes the public regime comparable to Stage 1448 at
matched `Y` and `n`: the entire difference is the three deductions,
and the stage derives exactly when they break a floor that the gross
surplus would have cleared, and exactly how much leakage a stated
floor can tolerate. Accountability of the trust is not derived from
the budget identity and is not claimed.

**Results.**

* `budget_identity`: transfers plus administration, reserve and leakage exhaust gross surplus exactly.
* `transfer_floor_iff`: the per-citizen transfer clears floor `f` exactly when deductions plus `n * f` fit inside `Y`.
* `leakage_tolerance`: leakage is at most the stated bound exactly when the floor survives, in the stated form.
* `deductions_hurt_transfer`: raising any deduction weakly lowers the transfer at positive `n`.
* `gross_enough_net_below_floor_NEGATIVE (NEGATIVE)`: gross `300` clears a `20` floor for `10` citizens, but deductions of `120` leave a transfer of `18`.
* `public_productive_capital_regime (headline)`: budget identity and floor condition joined.
* `witness_concrete`: a concrete non-vacuity witness at stated numbers.

**Supplied:** the gross surplus, administration cost, reserve, leakage, citizen count and stated floor. No tax base, political process, audit technology or legal form for the trust is supplied; leakage is a stated number, not a derived behaviour.
**Derived:** the net transfer, the budget identity, the exact floor condition, the leakage tolerance bound, monotonicity in deductions, and the NEGATIVE.

**Built on.** `OwnershipDistribution` (Stage 250) and `AutomationOwnership` (Stage 251) for the landed distribution identities; neighbouring draft stages 1447, 1448, 1450 and 1451 are prose-cited only, not imported.

**Status: PARTIAL.** The public-trust budget layer is complete as stated. Not yet joined: governance and capture of the trust (Stage 1457), evidence and accountability for its accounts (Stage 1455), endogenous size of administration and leakage, public investment choice, and general-equilibrium closure.

**Not claimed.** No claim that a public trust will keep deductions or leakage at any stated level, that public ownership is superior or inferior to the other regimes outside the matched arithmetic of Stage 1451, or any number about a real state or trust.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`PublicGoodsAndCollectiveInvestment.public_capital_reproduction`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
-/

namespace PublicProductiveCapitalRegime

noncomputable section

/-- Equal per-citizen transfer after administration, reserve, leakage. -/
def publicTransfer (Y a r l n : ℝ) : ℝ := (Y - a - r - l) / n

theorem budget_identity (Y a r l n : ℝ) (hn : n ≠ 0) :
    n * publicTransfer Y a r l n + a + r + l = Y := by
  unfold publicTransfer
  field_simp
  ring

theorem transfer_floor_iff (Y a r l n f : ℝ) (hn : 0 < n) :
    f ≤ publicTransfer Y a r l n ↔ a + r + l + n * f ≤ Y := by
  unfold publicTransfer
  rw [le_div_iff₀ hn]
  constructor <;> intro h <;> linarith [h]

theorem leakage_tolerance (Y a r l n f : ℝ) (hn : 0 < n) :
    f ≤ publicTransfer Y a r l n ↔ l ≤ Y - a - r - n * f := by
  rw [transfer_floor_iff Y a r l n f hn]
  constructor <;> intro h <;> linarith

theorem deductions_hurt_transfer {Y a r l₁ l₂ n : ℝ} (hn : 0 < n)
    (hl : l₁ ≤ l₂) :
    publicTransfer Y a r l₂ n ≤ publicTransfer Y a r l₁ n := by
  unfold publicTransfer
  apply div_le_div_of_nonneg_right _ hn.le
  linarith

/-- NEGATIVE: gross surplus clearing the floor is not net transfer
clearing the floor. -/
theorem gross_enough_net_below_floor_NEGATIVE :
    (10 : ℝ) * 20 ≤ 300 ∧ publicTransfer 300 60 40 20 10 = 18 ∧
    publicTransfer 300 60 40 20 10 < 20 := by
  unfold publicTransfer
  norm_num

theorem public_productive_capital_regime (Y a r l n f : ℝ)
    (hn : 0 < n) :
    n * publicTransfer Y a r l n + a + r + l = Y ∧
    (f ≤ publicTransfer Y a r l n ↔ a + r + l + n * f ≤ Y) := by
  exact ⟨budget_identity Y a r l n (ne_of_gt hn),
    transfer_floor_iff Y a r l n f hn⟩

theorem witness_concrete :
    publicTransfer 400 50 50 0 10 = 30 ∧
    (10 : ℝ) * publicTransfer 400 50 50 0 10 + 50 + 50 + 0 = 400 ∧
    (20 : ℝ) ≤ publicTransfer 400 50 50 0 10 := by
  unfold publicTransfer
  norm_num

#print axioms PublicProductiveCapitalRegime.publicTransfer
#print axioms PublicProductiveCapitalRegime.budget_identity
#print axioms PublicProductiveCapitalRegime.transfer_floor_iff
#print axioms PublicProductiveCapitalRegime.leakage_tolerance
#print axioms PublicProductiveCapitalRegime.deductions_hurt_transfer
#print axioms PublicProductiveCapitalRegime.gross_enough_net_below_floor_NEGATIVE
#print axioms PublicProductiveCapitalRegime.public_productive_capital_regime
#print axioms PublicProductiveCapitalRegime.witness_concrete


end


/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `PublicGoodsAndCollectiveInvestment.public_capital_reproduction`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀
  (c : PublicGoodsAndCollectiveInvestment.CollectiveSystem),
  PublicGoodsAndCollectiveInvestment.nextPublicStock c - c.publicStock =
      c.collectiveInvestment - PublicGoodsAndCollectiveInvestment.replacementNeed c ∧
    (c.publicStock ≤ PublicGoodsAndCollectiveInvestment.nextPublicStock c ↔
        PublicGoodsAndCollectiveInvestment.replacementNeed c ≤ c.collectiveInvestment) ∧
      (PublicGoodsAndCollectiveInvestment.nextPublicStock c = c.publicStock ↔
          c.collectiveInvestment = PublicGoodsAndCollectiveInvestment.replacementNeed c) ∧
        (c.collectiveInvestment ≤ PublicGoodsAndCollectiveInvestment.replacementNeed c →
            PublicGoodsAndCollectiveInvestment.nextPublicStock c =
              c.publicStock - (PublicGoodsAndCollectiveInvestment.replacementNeed c - c.collectiveInvestment)) ∧
          (PublicGoodsAndCollectiveInvestment.replacementNeed c + c.upkeep ≤ c.collectiveInvestment →
            (0 ≤ c.upkeep → c.publicStock ≤ PublicGoodsAndCollectiveInvestment.nextPublicStock c) ∧
              0 ≤ c.collectiveInvestment - PublicGoodsAndCollectiveInvestment.replacementNeed c - c.upkeep) :=
  @PublicGoodsAndCollectiveInvestment.public_capital_reproduction
#print axioms PublicProductiveCapitalRegime.headline_bridge

end PublicProductiveCapitalRegime
