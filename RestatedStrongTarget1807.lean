/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CanonicalBridge1804
import FirmEntryContestability1805

/-!
# ESC successor base, s_eq dependency, restated Strong target
(Stage 1807)

Status: PARTIAL. Counts unchanged 0 closed / 2 NEGATIVE /
10 PARTIAL, no upgrade. Everything is on the one dated
economy of Stage 1803 as bridged in Stage 1804: primitives
are rules, state is `K, Kc, x`, beta is patience, the saving
rate is the derived log-regime optimum, saving amounts are
rate times income, aggregate saving `S` is their sum, omega
allocation is meaningful only for `S > 0`, the successor
base is depreciated legacy value plus retained earnings,
goods investment is `I = S + R`, the claim price is
`ph = S / (S + R)` in the positive regime, and the zero
regime is separate (explicit nonzero hypotheses below).

Exact results. The ESC successor base `escBase` (legacy
plus retained) and post-issuance stock `escPost = escBase
+ S` satisfy the stock-flow identity: successor capital
plus successor compute capital equals `escPost`, and each
successor claim times `escPost` equals the incumbent base
share plus the lambda saving allocation plus the equal
grant. The legacy `s_eq` condition of Stage 1804 is
exactly a gap equation: aggregate saving minus
patience-weighted shares times profit equals the patience
gap times surviving capital. Under homogeneous beta,
aggregate saving is the common saving rate times total
income (dividend plus endowments plus wage bill), so
`s_eq` is restated purely in primitives. The restated
Strong target is the conjunction of derived legs (budget,
goods, claim clearing, sector sum, ESC stock-flow,
successor claim accounting, household log optimum) and
holds for every dated state in the stated domain by
composition with Stages 1803 and 1804. The Stage 1803
witness satisfies the restated target with `S = 3/4`,
`ph = 1/2`, `escBase = 7/4`, `escPost = 5/2`, while
failing legacy `s_eq`, failing canonical date equilibrium,
and having esc book assets `2` different from `escBase`;
with two holders the esc book base and the successor base
also give different successor shares. So the obstruction
is the legacy `s_eq` and esc timing identification, not
the restated legs. General Strong existence is not
claimed.
-/

namespace RestatedStrongTarget1807

open ConstructiveDatedEconomy1803 CanonicalBridge1804
open FirmEntryContestability1805

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
variable (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)

/-- ESC successor base: depreciated legacy value plus
retained earnings. This is the incumbent base in the
Stage 1803 successor share rule, not the canonical esc
book stock `K + Kc`. -/
def escBase : ℝ := legacyValue par z + retained par t z

omit [Fintype J] [Nonempty I] in
/-- Identification with Stage 1805 legacy base. -/
theorem escBase_eq_legacyBase :
    escBase par t z = legacyBase par t z :=
  rfl

/-- Post-issuance ESC stock: successor base plus aggregate
saving, the denominator of the successor share rule. -/
noncomputable def escPost : ℝ :=
  escBase par t z + aggregateSaving par t z

omit [Fintype J] [Nonempty I] in
/-- ESC stock-flow: successor productive plus compute
capital equals the post-issuance stock. Successor capital
is legacy plus investment split, investment is aggregate
saving plus retained, so the total is legacy plus retained
plus aggregate saving. Composition with Stage 1803
`investment_split`. -/
theorem esc_stock_flow :
    (successor par t z).K + (successor par t z).Kc
      = escPost par t z := by
  have hsplit := investment_split par t z
  have hinv : investment par t z
      = aggregateSaving par t z + retained par t z := rfl
  show (1 - par.delta) * z.K + invK par t z
      + ((1 - par.deltaC) * z.Kc + invC par t z)
    = escPost par t z
  simp only [escPost, escBase, legacyValue]
  linarith

omit [Fintype J] [Nonempty I] in
/-- Successor claim accounting: each successor share times
the post-issuance stock is the incumbent claim on the
successor base plus the lambda fraction of own saving
plus the equal grant of aggregate saving. This is the
Stage 1803 successor share rule cleared of its
denominator, valid off the zero post-issuance regime. -/
theorem successor_claim_accounting
    (hden : escPost par t z ≠ 0) (i : I) :
    (successor par t z).x i * escPost par t z
      = escBase par t z * z.x i
        + par.lam * savingAmount par t z i
        + (1 - par.lam) * aggregateSaving par t z
          / (Fintype.card I : ℝ) := by
  have hsum : ∑ j, savingAmount par t z j
      = aggregateSaving par t z := rfl
  have hden' : escBase par t z
      + ∑ j, savingAmount par t z j ≠ 0 := by
    rw [hsum]
    exact hden
  show (escBase par t z * z.x i
        + par.lam * savingAmount par t z i
        + (1 - par.lam) * (∑ j, savingAmount par t z j)
          / (Fintype.card I : ℝ))
      / (escBase par t z + ∑ j, savingAmount par t z j)
      * escPost par t z = _
  rw [show escPost par t z
        = escBase par t z + ∑ j, savingAmount par t z j from rfl,
    div_mul_cancel₀ _ hden', hsum]

omit [Fintype J] [Nonempty I] in
/-- The `s_eq` dependency, exact: the Stage 1804 legacy
`s_eq` condition holds if and only if aggregate saving
minus patience-weighted shares times profit equals the
patience gap (weighted beta minus one) times surviving
capital. Dividend plus retained is profit, so `s_eq` is
one scalar gap equation in derived quantities, not a
consequence of the constructive definitions. -/
theorem seq_iff_gap :
    SEqCondition par t z ↔
      aggregateSaving par t z
        - (∑ i, par.beta i * z.x i) * profit par t z
      = ((∑ i, par.beta i * z.x i) - 1)
        * ((1 - par.delta) * z.K) := by
  simp only [SEqCondition, dividend]
  constructor <;> intro h <;> linear_combination h

omit [Fintype J] [Nonempty I] in
/-- Homogeneous beta: if every patience equals `b` and
shares sum to one, aggregate saving is the common derived
saving rate `b / (1 + b)` times total income, where total
income is dividend plus endowments plus the wage bill. -/
theorem homogeneous_aggregateSaving (b : ℝ)
    (hbeta : ∀ i, par.beta i = b) (hx : ∑ i, z.x i = 1) :
    aggregateSaving par t z
      = (b / (1 + b)) * (dividend par t z
          + ∑ i, par.endowment t i
          + Fintype.card I * wage par t z) := by
  have hinc : ∑ i, income par t z i
      = dividend par t z + ∑ i, par.endowment t i
        + Fintype.card I * wage par t z := by
    simp [income, nonLabourIncome, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx]
  have hsave : ∀ i, savingAmount par t z i
      = (b / (1 + b)) * income par t z i := by
    intro i
    simp only [savingAmount, saveRate, hbeta i]
  calc aggregateSaving par t z
      = ∑ i, (b / (1 + b)) * income par t z i :=
        Finset.sum_congr rfl (fun i _ => hsave i)
    _ = (b / (1 + b)) * ∑ i, income par t z i := by
        rw [Finset.mul_sum]
    _ = (b / (1 + b)) * (dividend par t z
          + ∑ i, par.endowment t i
          + Fintype.card I * wage par t z) := by
        rw [hinc]

omit [Fintype J] [Nonempty I] in
/-- Homogeneous beta `s_eq` in primitives: composing the
gap equation with homogeneous aggregate saving, legacy
`s_eq` is the common saving rate times total income minus
`b` times profit equals the patience gap times surviving
capital. Nothing on either side is supplied. -/
theorem seq_homogeneous_iff (b : ℝ)
    (hbeta : ∀ i, par.beta i = b) (hx : ∑ i, z.x i = 1) :
    SEqCondition par t z ↔
      (b / (1 + b)) * (dividend par t z
          + ∑ i, par.endowment t i
          + Fintype.card I * wage par t z)
        - b * profit par t z
      = (b - 1) * ((1 - par.delta) * z.K) := by
  have hb : ∑ i, par.beta i * z.x i = b := by
    simp_rw [hbeta]
    rw [← Finset.mul_sum, hx, mul_one]
  rw [seq_iff_gap par t z,
    homogeneous_aggregateSaving par t z b hbeta hx, hb]

/-- Restated Strong target: the conjunction of derived
legs only. Budget, goods accounting, claim clearing,
sector sum, ESC stock-flow, successor claim accounting,
and the household log optimum leg. No legacy `s_eq`, no
esc book-stock identification, no supplied outcome. -/
def RestatedStrongTarget : Prop :=
  (∀ i, consumption par t z i + savingAmount par t z i
      = income par t z i)
    ∧ (∑ i, consumption par t z i) + investment par t z
        = output par t z + ∑ i, par.endowment t i
    ∧ claimPrice par t z * investment par t z
        = aggregateSaving par t z
    ∧ ∑ j, sector par z j = z.K
    ∧ (successor par t z).K + (successor par t z).Kc
        = escPost par t z
    ∧ (∀ i, (successor par t z).x i * escPost par t z
        = escBase par t z * z.x i
          + par.lam * savingAmount par t z i
          + (1 - par.lam) * aggregateSaving par t z
            / (Fintype.card I : ℝ))
    ∧ ∀ i, 0 < par.beta i → 0 < income par t z i →
        ∀ R c a : ℝ, 0 < R → 0 < c → 0 < a →
          c + a = income par t z i →
          Real.log c + par.beta i * Real.log (R * a)
            ≤ Real.log (consumption par t z i)
              + par.beta i
                * Real.log (R * savingAmount par t z i)

/-- Headline PARTIAL restated target. In the explicit
domain (shares sum to one, positive total capacity in the
nonzero form, investment nonzero, post-issuance stock
nonzero) every restated leg holds by composition with
Stage 1803 budget, goods, claim clearing, sector sum and
household optimum, plus the ESC identities above. This is
not general Strong existence and does not derive legacy
`s_eq`. -/
theorem restated_target_PARTIAL (hx : ∑ i, z.x i = 1)
    (hcap : ∑ j, par.capacity j ≠ 0)
    (hI : investment par t z ≠ 0)
    (hden : escPost par t z ≠ 0) :
    RestatedStrongTarget par t z := by
  refine ⟨budget par t z, goods_accounting par t z hx,
    claimPrice_clearing par t z hI, sector_sum par z hcap,
    esc_stock_flow par t z,
    successor_claim_accounting par t z hden,
    fun i hb hy R c a hR hc ha hbud =>
      household_optimum par t z i hb hy hR hc ha hbud⟩

/-- Concrete witness applying the headline at the Stage
1803 witness: aggregate saving `3/4`, claim price `1/2`,
successor base `7/4`, post-issuance stock `5/2`, and
successor capital total `5/2`, with every restated leg
holding. -/
theorem witness_restated :
    RestatedStrongTarget witnessPar 0 witnessState
      ∧ aggregateSaving witnessPar 0 witnessState = 3 / 4
      ∧ claimPrice witnessPar 0 witnessState = 1 / 2
      ∧ escBase witnessPar 0 witnessState = 7 / 4
      ∧ escPost witnessPar 0 witnessState = 5 / 2
      ∧ (successor witnessPar 0 witnessState).K
          + (successor witnessPar 0 witnessState).Kc
        = 5 / 2 := by
  have hw := ConstructiveDatedEconomy1803.witness_concrete
  have hbase : escBase witnessPar 0 witnessState = 7 / 4 := by
    norm_num [escBase, legacyValue, retained, profit, output,
      witnessPar, witnessState]
  have hpost : escPost witnessPar 0 witnessState = 5 / 2 := by
    unfold escPost
    rw [hbase, hw.2.2.1]
    norm_num
  refine ⟨restated_target_PARTIAL witnessPar 0 witnessState
      ?_ ?_ ?_ ?_,
    hw.2.2.1, hw.2.2.2, hbase, hpost, ?_⟩
  · simp [witnessState]
  · simp [witnessPar]
  · norm_num [investment, aggregateSaving, savingAmount,
      income, nonLabourIncome, wage, labour, dividend,
      retained, profit, output, saveRate, witnessPar,
      witnessState]
  · rw [hpost]
    norm_num
  · rw [esc_stock_flow witnessPar 0 witnessState, hpost]

/-- Legacy identification fails at the same witness that
satisfies the restated target: legacy `s_eq` fails,
canonical date equilibrium fails, and esc book assets `2`
differ from the successor base `7/4`. Composition with
Stage 1804 `witness_concrete`. The obstruction is the
legacy timing identification, not the restated legs. -/
theorem legacy_not_restated :
    RestatedStrongTarget witnessPar 0 witnessState
      ∧ ¬ SEqCondition witnessPar 0 witnessState
      ∧ ¬ CanonicalJointTuple.DateEquilibrium
          (canonPar witnessPar 0) 0
          (bridgeState (Fin 1) witnessPar 0 witnessState)
      ∧ (bridgeState (Fin 1) witnessPar 0 witnessState).escAssets
          ≠ escBase witnessPar 0 witnessState := by
  have h := CanonicalBridge1804.witness_concrete
  refine ⟨witness_restated.1, h.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, ?_⟩
  rw [h.2.2.2.2.2.2.1, witness_restated.2.2.2.1]
  norm_num

/-- NEGATIVE, same constructive model: with two holders
the esc book base and the successor base give different
successor shares, so canonical successor equilibrium
fails; at the one-holder witness legacy `s_eq` fails and
esc book assets differ from the successor base. The
legacy base cannot be substituted for `escBase`.
Composition with Stage 1804 `obstructions_NEGATIVE`. -/
theorem legacy_base_NEGATIVE :
    ¬ CanonicalJointTuple.SuccessorEquilibrium
        (canonPar witnessPar2 0)
        (bridgeState (Fin 1) witnessPar2 0 witnessState2)
        (bridgeState (Fin 1) witnessPar2 1
          (successor witnessPar2 0 witnessState2))
      ∧ ¬ SEqCondition witnessPar 0 witnessState
      ∧ (bridgeState (Fin 1) witnessPar 0 witnessState).escAssets
          ≠ escBase witnessPar 0 witnessState :=
  ⟨CanonicalBridge1804.obstructions_NEGATIVE.2.2.2.2,
    legacy_not_restated.2.1, legacy_not_restated.2.2.2⟩

/-- NEGATIVE dropping the nonzero-investment hypothesis
of the headline: with retained share `-2 / 3` at the
witness state, investment is zero while aggregate saving
is `3 / 2`, so claim clearing fails. The nonzero domain
is therefore load-bearing, not decorative. -/
theorem zero_investment_NEGATIVE :
    investment { witnessPar with retainedShare := -2 / 3 }
        0 witnessState = 0
      ∧ aggregateSaving
          { witnessPar with retainedShare := -2 / 3 }
          0 witnessState = 3 / 2
      ∧ ¬ claimPrice
            { witnessPar with retainedShare := -2 / 3 }
            0 witnessState
          * investment
              { witnessPar with retainedShare := -2 / 3 }
              0 witnessState
        = aggregateSaving
            { witnessPar with retainedShare := -2 / 3 }
            0 witnessState := by
  norm_num [investment, aggregateSaving, savingAmount, income,
    nonLabourIncome, wage, labour, dividend, retained, profit,
    output, saveRate, claimPrice, witnessPar, witnessState]

end RestatedStrongTarget1807

#print axioms RestatedStrongTarget1807.restated_target_PARTIAL
#print axioms RestatedStrongTarget1807.seq_iff_gap
#print axioms RestatedStrongTarget1807.witness_restated
#print axioms RestatedStrongTarget1807.legacy_not_restated
#print axioms RestatedStrongTarget1807.legacy_base_NEGATIVE
#print axioms RestatedStrongTarget1807.escBase_eq_legacyBase
#print axioms RestatedStrongTarget1807.zero_investment_NEGATIVE
