/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DebtContractPrimitive
import ComputeLossIncidence
import ShockIncidence
import ShockSharing
import ComputeSupplierOwnerLossPriority

/-!
# Loss incidence in the two regimes (Stage 1296)

Milestone 8 compares one restricted economy with interest-bearing
debt banned (R0, ownership and profit-sharing only) and allowed
(R1). This stage joins the two loss-incidence structures to the
Stage 1291 debt contract. Capital is `F + E`: a fixed claim of
face `F` (Stage 1291 `face`, gross rate times principal) and an
equity cushion `E`. Against receipts `R s` in state `s` the loss
is `lossOf F E R s = max ((F + E) - R s) 0`. In R0 the same loss
is split pro rata by owner shares `w`. In R1 the borrower
absorbs first, up to the cushion `E`, and the lender bears
exactly the Stage 807 shortfall `max (F - R s) 0` beyond it,
positive exactly in the default states `R s < F`.

Every leg is tagged by quantifier: pathwise (statewise),
in expectation under a supplied law, or stationary-law. No
stationary-law claim is made here; expectation legs are derived
from statewise exhaustion and are never run in place of the
statewise profile (Stage 1192 discipline).

**Results.** R0 incidence is proportional, exhausts the loss
statewise, and has no default state: no owner's share of the
loss exceeds the loss, so its shortfall is zero
(`r0_pro_rata`, Stage 1201 `equity_incidence_proportional` form
and Stage 807 `own_shortfall_zero`). R1 incidence is the Stage
1201 capped form at this stage's face and cushion: exhaustion,
lender leg equal to the shortfall, positivity exactly on
default states, borrower leg capped at `E`, and the flip point
`F / α` against an equal-value equity share `α`
(`r1_borrower_first_lender_beyond`, Stage 1201
`fixed_claim_incidence_concentrated`). Both arms exhaust the
same loss, statewise and in expectation under every supplied
law (`both_exhaust_same_loss`, Stage 1201 `incidence_exhausts`).
At equal expected payment an ownership share `α` exists
(Stage 807 `equal_value`, `equal_value_calibration`), and the
first-loss bearer carries weakly more under debt than the
corresponding equity share, strictly when the loss is positive
and below total capital (`concentration_first_loss`, Stage 361
`debt_shifts_to_entrepreneur`): concentration is a property of
the assignment, not of the total. Seniority in the Stage 1214
waterfall likewise assigns without reducing
(`seniority_assigns_not_reduces`, Stage 1291
`waterfall_debt_exhausts` and Stage 1214
`priority_not_elimination`).

**NEGATIVE.** `incidence_not_elimination_regimes`: total loss is
identical in both arms, statewise; debt reallocates the loss,
it never reduces it (Stage 1201 `incidence_not_elimination`
transported). `equal_expected_not_equal_risk_regimes`: equal
expected incidence is not equal risk — flat and spread profiles
with the same mean are ranked strictly by every strictly
concave utility (Stage 1201
`equal_expected_incidence_not_equal_risk` transported), so the
regime comparison must not be run on means alone.

**Built on.** Stage 1291 `DebtContractPrimitive` (face, payoff,
waterfall debt leg), Stage 1201 `ComputeLossIncidence`
(`equityIncidence`, `cappedIncidence`, `Exhausts`,
`fixed_claim_incidence_concentrated`, `incidence_exhausts`, the
two NEGATIVEs), Stage 807 `ShockIncidence` (`shortfall`,
`defaults`, `equal_value`, `own_shortfall_zero`), Stage 361
`ShockSharing` (`debt_shifts_to_entrepreneur`,
`small_loss_all_on_entrepreneur`, `debt_wipeout`), Stage 1214
`ComputeSupplierOwnerLossPriority` (`Waterfall`,
`priority_not_elimination`).

**Status: PARTIAL.** The incidence legs are proved as stated,
by transport of Stages 1201/807/361; the new content is the
regime join and the concentration comparison. Receipts, face,
cushion and shares are supplied; no equilibrium, rate
formation, collateral or welfare claim is made here (Stages
1292, 1295, 1299).

**Not claimed.** That either regime's incidence is
welfare-superior, that the equal-value share `α` is an
equilibrium object, or that concentration at the first-loss
bearer settles the distribution across all bearers. Default
cascades through settlement are Stage 1298.
-/

namespace LossIncidenceRegimes

open scoped BigOperators

/-- Statewise loss against capital `F + E` (face plus equity
cushion) at receipts `R s`. -/
def lossOf {S : Type*} (F E : ℝ) (R : S → ℝ) (s : S) : ℝ :=
  max ((F + E) - R s) 0

/-- R0 incidence: the loss split pro rata by owner shares `w`
(Stage 1201 `equityIncidence`). -/
def r0Incidence {S κ : Type*} (w : κ → ℝ) (F E : ℝ) (R : S → ℝ) :
    ComputeLossIncidence.Incidence S κ :=
  ComputeLossIncidence.equityIncidence w (lossOf F E R)

/-- R1 incidence: borrower (bearer `0`) absorbs first up to the
cushion `E`, lender (bearer `1`) takes the excess (Stage 1201
`cappedIncidence`). -/
def r1Incidence {S : Type*} (F E : ℝ) (R : S → ℝ) :
    ComputeLossIncidence.Incidence S (Fin 2) :=
  ComputeLossIncidence.cappedIncidence E (lossOf F E R)

/-- **R0: pro rata incidence, no default state (pathwise).**
Owner shares summing to one split the loss in proportion to
shares, exhaust it in every state, bear it nonnegatively, and
no owner's share exceeds the loss, so the shortfall against it
is zero in every state. -/
theorem r0_pro_rata {S κ : Type*} [Fintype κ]
    (w : κ → ℝ) (hw1 : ∑ k, w k = 1) (hw0 : ∀ k, 0 ≤ w k)
    (F E : ℝ) (R : S → ℝ) :
    ComputeLossIncidence.Exhausts (lossOf F E R)
        (r0Incidence w F E R) ∧
    (∀ k s, r0Incidence w F E R k s = w k * lossOf F E R s ∧
      0 ≤ r0Incidence w F E R k s) ∧
    (∀ k s, ShockIncidence.shortfall
      (r0Incidence w F E R k s) (lossOf F E R s) = 0) := by
  have hwle : ∀ k, w k ≤ 1 := by
    intro k
    have hsingle : w k ≤ ∑ j, w j :=
      Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ k)
    linarith
  refine ⟨fun s => ?_, fun k s => ⟨rfl, ?_⟩, fun k s => ?_⟩
  · show ∑ k, w k * lossOf F E R s = lossOf F E R s
    rw [← Finset.sum_mul, hw1, one_mul]
  · exact mul_nonneg (hw0 k) (le_max_right _ _)
  · show ShockIncidence.shortfall (w k * lossOf F E R s)
      (lossOf F E R s) = 0
    exact ShockIncidence.own_shortfall_zero (α := w k)
      (r := lossOf F E R s) (hwle k) (le_max_right _ _)

/-- **R1: borrower first, lender beyond default (pathwise).**
The capped incidence at face `F` and cushion `E` exhausts the
loss; the lender leg is exactly the Stage 807 shortfall,
positive exactly in the default states; the borrower leg never
exceeds the cushion; and against an equity share `α` the fixed
claim does weakly better below the flip point `F / α` and
weakly worse above it. Stage 1201
`fixed_claim_incidence_concentrated` at this stage's objects,
with the lender payoff identified as the Stage 1291
`debtPayoff`. -/
theorem r1_borrower_first_lender_beyond {S : Type*} [Fintype S]
    (F E : ℝ) (hE : 0 ≤ E) (R : S → ℝ) :
    ComputeLossIncidence.Exhausts (lossOf F E R)
        (r1Incidence F E R) ∧
    (∀ s, r1Incidence F E R 1 s
      = ShockIncidence.shortfall F (R s)) ∧
    (∀ s, 0 < r1Incidence F E R 1 s
      ↔ s ∈ ShockIncidence.defaults F R) ∧
    (∀ s, r1Incidence F E R 0 s ≤ E) ∧
    (∀ α r : ℝ, 0 < α → α ≤ 1 → 0 ≤ r → r ≤ F / α →
      α * r ≤ DebtContractPrimitive.debtPayoff F r) ∧
    (∀ α r : ℝ, 0 < α → F / α ≤ r →
      DebtContractPrimitive.debtPayoff F r ≤ α * r) := by
  have h := ComputeLossIncidence.fixed_claim_incidence_concentrated
    F E hE R
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun α r hα hα1 hr ht => h.2.2.2.2.2.1 α r hα hα1 hr ht,
    fun α r hα ht => h.2.2.2.2.2.2 α r hα ht⟩

/-- **Both arms exhaust the same loss (pathwise, then in
expectation).** Statewise totals coincide in R0 and R1, and
under every supplied law `π` expected bearer incidence sums to
expected loss in each arm. The expectation legs are derived
from statewise exhaustion (Stage 1201 `incidence_exhausts`),
not assumed. -/
theorem both_exhaust_same_loss {S κ : Type*} [Fintype S]
    [Fintype κ] (w : κ → ℝ) (hw1 : ∑ k, w k = 1)
    (hw0 : ∀ k, 0 ≤ w k) (F E : ℝ) (hE : 0 ≤ E) (R : S → ℝ)
    (π : S → ℝ) :
    (∀ s, ∑ k, r0Incidence w F E R k s
      = ∑ k, r1Incidence F E R k s) ∧
    (∑ k, ∑ s, π s * r0Incidence w F E R k s
      = ∑ s, π s * lossOf F E R s) ∧
    (∑ k, ∑ s, π s * r1Incidence F E R k s
      = ∑ s, π s * lossOf F E R s) := by
  have h0 := (r0_pro_rata w hw1 hw0 F E R).1
  have h1 := (r1_borrower_first_lender_beyond F E hE R).1
  exact ⟨fun s => by rw [h0 s, h1 s],
    (ComputeLossIncidence.incidence_exhausts (lossOf F E R)
      (r0Incidence w F E R) h0 π).2.2,
    (ComputeLossIncidence.incidence_exhausts (lossOf F E R)
      (r1Incidence F E R) h1 π).2.2⟩

/-- **Equal-value calibration (in expectation).** For face
`F ≥ 0` and positive expected receipts there is an ownership
share `α ∈ [0, 1]` paying the investor the same expected
amount as the Stage 1291 debt payoff (Stage 807
`equal_value`). The comparison of incidence profiles is then
at equal expected payment; the profiles still differ statewise
by the flip-point legs of
`r1_borrower_first_lender_beyond`. -/
theorem equal_value_calibration {S : Type*} [Fintype S]
    {π R : S → ℝ} {F : ℝ} (hπ : ∀ s, 0 ≤ π s)
    (hR : ∀ s, 0 ≤ R s) (hF : 0 ≤ F)
    (hE : 0 < ShockIncidence.E π R) :
    ∃ α, 0 ≤ α ∧ α ≤ 1 ∧
      α * ShockIncidence.E π R
        = ShockIncidence.E π
            (fun s => DebtContractPrimitive.debtPayoff F (R s)) :=
  ShockIncidence.equal_value (π := π) (R := R) (D := F) hπ hR hF hE

/-- **Concentration at the first-loss bearer (pathwise).**
Against equity stakes `E` (borrower) and `F` (outside owners)
and a loss `L` with `0 ≤ L ≤ E + F`, the borrower's debt
incidence `min L E` is weakly above the borrower's equity
incidence `E / (E + F) * L`, and the lender's incidence is
weakly below the outside owners' equity incidence (Stage 361
`debt_shifts_to_entrepreneur`). The borrower leg is strict
when `0 < L < E + F`. A loss at or below the cushion falls
entirely on the borrower; a loss at or above the cushion wipes
the borrower out exactly. -/
theorem concentration_first_loss (E F L : ℝ) (hE : 0 < E)
    (hF : 0 < F) (hL : 0 ≤ L) (hLV : L ≤ E + F) :
    ShockSharing.eqEntrepreneur E F L
        ≤ ShockSharing.debtEntrepreneur E L ∧
    ShockSharing.debtCreditor E L
        ≤ ShockSharing.eqOutsider E F L ∧
    (0 < L → L < E + F →
      ShockSharing.eqEntrepreneur E F L
        < ShockSharing.debtEntrepreneur E L) ∧
    (L ≤ E → ShockSharing.debtCreditor E L = 0 ∧
      ShockSharing.debtEntrepreneur E L = L) ∧
    (E ≤ L → E - ShockSharing.debtEntrepreneur E L = 0) := by
  have hshift := ShockSharing.debt_shifts_to_entrepreneur
    E F L hE hF hL hLV
  refine ⟨hshift.1, hshift.2, fun hLpos hLlt => ?_,
    fun h => ShockSharing.small_loss_all_on_entrepreneur E L h,
    fun h => ShockSharing.debt_wipeout E L h⟩
  have hprop := (ShockSharing.equity_proportional E F L hE hF).2
  rw [hprop]
  unfold ShockSharing.debtEntrepreneur
  rcases le_total L E with h | h
  · rw [min_eq_left h, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  · rw [min_eq_right h, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith

/-- **Seniority assigns, it does not reduce (pathwise).** With
the Stage 1291 debt leg inserted in the Stage 1214 waterfall,
supplier, replacement, debt and owner payments exhaust the
smaller of receipts and total dues; and when receipts fall
short of the original dues, not every leg can be paid in full
and the shortfalls sum to the total shortfall (Stage 1214
`priority_not_elimination`). -/
theorem seniority_assigns_not_reduces
    (w : ComputeSupplierOwnerLossPriority.Waterfall) (F : ℝ)
    (hr : 0 ≤ w.receipts) (hs : 0 ≤ w.supplierDue)
    (hp : 0 ≤ w.replacementDue) (hF : 0 ≤ F)
    (ho : 0 ≤ w.ownerDue)
    (hshort : w.receipts
      < w.supplierDue + w.replacementDue + w.ownerDue) :
    (ComputeSupplierOwnerLossPriority.paySupplier w +
        ComputeSupplierOwnerLossPriority.payReplacement w +
        DebtContractPrimitive.payDebt w F +
        DebtContractPrimitive.payOwnerAfterDebt w F =
      min w.receipts
        (w.supplierDue + w.replacementDue + F + w.ownerDue)) ∧
    ¬ (ComputeSupplierOwnerLossPriority.paySupplier w
        = w.supplierDue ∧
      ComputeSupplierOwnerLossPriority.payReplacement w
        = w.replacementDue ∧
      ComputeSupplierOwnerLossPriority.payOwner w = w.ownerDue) ∧
    ((w.supplierDue
        - ComputeSupplierOwnerLossPriority.paySupplier w) +
      (w.replacementDue
        - ComputeSupplierOwnerLossPriority.payReplacement w) +
      (w.ownerDue
        - ComputeSupplierOwnerLossPriority.payOwner w)
      = w.supplierDue + w.replacementDue + w.ownerDue
        - w.receipts) :=
  ⟨DebtContractPrimitive.waterfall_debt_exhausts w F hr hs hp hF ho,
    (ComputeSupplierOwnerLossPriority.priority_not_elimination.{0}
      w hr hs hp ho hshort).1,
    (ComputeSupplierOwnerLossPriority.priority_not_elimination.{0}
      w hr hs hp ho hshort).2.1⟩

/-- **NEGATIVE: incidence is not elimination.** Neither arm's
total incidence falls below the loss in any state, and bearer
caps summing below the loss are incompatible with exhaustion
in either arm. Debt reallocates the loss between borrower and
lender; the total is the ownership total, statewise. Stage
1201 `incidence_not_elimination` transported to both arms. -/
theorem incidence_not_elimination_regimes {S κ : Type*}
    [Fintype S] [Fintype κ] (w : κ → ℝ) (hw1 : ∑ k, w k = 1)
    (hw0 : ∀ k, 0 ≤ w k) (F E : ℝ) (hE : 0 ≤ E) (R : S → ℝ) :
    (∀ s, ¬ ∑ k, r0Incidence w F E R k s < lossOf F E R s) ∧
    (∀ s, ¬ ∑ k, r1Incidence F E R k s < lossOf F E R s) ∧
    (∀ (a : Fin 2 → ℝ) (s : S),
      (∀ k, r1Incidence F E R k s ≤ a k) →
      ∑ k, a k < lossOf F E R s → False) := by
  have h0 := ComputeLossIncidence.incidence_not_elimination
    (S := S) (κ := κ) (ι := Fin 1) (lossOf F E R)
    (r0Incidence w F E R) (r0_pro_rata w hw1 hw0 F E R).1
    (fun _ _ => 0) (fun _ _ => 0) (fun t => by simp)
  have h1 := ComputeLossIncidence.incidence_not_elimination
    (S := S) (κ := Fin 2) (ι := Fin 1) (lossOf F E R)
    (r1Incidence F E R)
    (r1_borrower_first_lender_beyond F E hE R).1
    (fun _ _ => 0) (fun _ _ => 0) (fun t => by simp)
  exact ⟨h0.1, h1.1, h1.2.1⟩

/-- **NEGATIVE: equal expected incidence is not equal risk.**
A flat loss profile and a spread profile with the same mean
are ranked strictly by every strictly concave utility, at any
consumption level. The R0/R1 comparison at equal expected
payment (`equal_value_calibration`) therefore cannot be run
on means alone. Stage 1201
`equal_expected_incidence_not_equal_risk` transported. -/
theorem equal_expected_not_equal_risk_regimes (c : ℝ) :
    ((1 : ℝ) + 1) / 2 = (0 + 2) / 2 ∧
    (∀ u : ℝ → ℝ, StrictConcaveOn ℝ Set.univ u →
      (u (c - 0) + u (c - 2)) / 2 < u (c - 1)) :=
  ComputeLossIncidence.equal_expected_incidence_not_equal_risk c

/-- **Non-vacuity witness, computed.** Face `F = 3 / 2`,
cushion `E = 1 / 2`, capital `2`. Receipts before the shock
`![1, 2]`, after the negative shock `![1 / 2, 2]`, owners
`![1 / 2, 1 / 2]`. Pathwise: the bad-state loss is `3 / 2`,
the good-state loss `0`. R0 splits the bad-state loss
`3 / 4 + 3 / 4` pro rata. R1 puts `1 / 2` on the borrower (the
whole cushion) and the shortfall `1` on the lender, the bad
state being the unique default state; the largest single
bearer carries `1` in R1 against `3 / 4` in R0. Totals agree
statewise. In expectation under the equal law the loss is
`3 / 4` in both arms. -/
theorem loss_incidence_witness :
    lossOf (3 / 2) (1 / 2) ![1 / 2, 2] 0 = 3 / 2 ∧
    lossOf (3 / 2) (1 / 2) ![1 / 2, 2] 1 = 0 ∧
    r0Incidence ![1 / 2, 1 / 2] (3 / 2) (1 / 2) ![1 / 2, 2] 0 0
      = 3 / 4 ∧
    r0Incidence ![1 / 2, 1 / 2] (3 / 2) (1 / 2) ![1 / 2, 2] 1 0
      = 3 / 4 ∧
    r1Incidence (3 / 2) (1 / 2) ![1 / 2, 2] 0 0 = 1 / 2 ∧
    r1Incidence (3 / 2) (1 / 2) ![1 / 2, 2] 1 0 = 1 ∧
    r1Incidence (3 / 2) (1 / 2) ![1 / 2, 2] 1 1 = 0 ∧
    (0 : Fin 2) ∈ ShockIncidence.defaults (3 / 2) ![1 / 2, 2] ∧
    (1 : Fin 2) ∉ ShockIncidence.defaults (3 / 2) ![1 / 2, 2] ∧
    (3 / 4 : ℝ) < 1 ∧
    (∑ s, (1 / 2 : ℝ) * lossOf (3 / 2) (1 / 2) ![1 / 2, 2] s)
      = 3 / 4 := by
  refine ⟨by norm_num [lossOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons], by norm_num [lossOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons],
    by norm_num [r0Incidence, ComputeLossIncidence.equityIncidence,
      lossOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons],
    by norm_num [r0Incidence, ComputeLossIncidence.equityIncidence,
      lossOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons],
    by norm_num [r1Incidence, ComputeLossIncidence.cappedIncidence,
      lossOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons],
    by norm_num [r1Incidence, ComputeLossIncidence.cappedIncidence,
      lossOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons],
    by norm_num [r1Incidence, ComputeLossIncidence.cappedIncidence,
      lossOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons],
    by simp [ShockIncidence.defaults]; norm_num,
    by simp [ShockIncidence.defaults]; norm_num,
    by norm_num, by norm_num [Fin.sum_univ_two, lossOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]⟩

#print axioms LossIncidenceRegimes.lossOf
#print axioms LossIncidenceRegimes.r0Incidence
#print axioms LossIncidenceRegimes.r1Incidence
#print axioms LossIncidenceRegimes.r0_pro_rata
#print axioms LossIncidenceRegimes.r1_borrower_first_lender_beyond
#print axioms LossIncidenceRegimes.both_exhaust_same_loss
#print axioms LossIncidenceRegimes.equal_value_calibration
#print axioms LossIncidenceRegimes.concentration_first_loss
#print axioms LossIncidenceRegimes.seniority_assigns_not_reduces
#print axioms LossIncidenceRegimes.incidence_not_elimination_regimes
#print axioms LossIncidenceRegimes.equal_expected_not_equal_risk_regimes
#print axioms LossIncidenceRegimes.loss_incidence_witness

end LossIncidenceRegimes
