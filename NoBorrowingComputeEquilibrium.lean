/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** PARTIAL conditional KKT. A supplied clearing tuple is assumed. Wedge accounting is derived from supplied wealth, income and prices. Existence of the clearing tuple is OPEN here.
 Exact hollow leg: first conjunct returns supplied clearing verbatim. Household plans are not linked to clearing aggregates. That link is OPEN.

-/
import ConstrainedEuler
import HandToMouth
import CRRAComputeHouseholds
import JointGoodsLabourComputeClearing
import HouseholdPortfolioComputeEquilibrium

/-!
# Equilibrium with no-borrowing constraints (Stage 1183)

Households cannot borrow: saving carried out of every date satisfies `a i t ≥ 0`, and
there is no debt instrument to relax the constraint. Constrained and unconstrained
households coexist at the same prices. The single-agent theory is Stage 907
(`ConstrainedEuler`): a plan satisfying the Euler inequality
`β * R / c (t+1) ≤ 1 / c t`, with equality wherever it saves, is optimal among
no-borrowing plans. Stage 1128 (`HandToMouth`) is the worker form. This stage puts
those KKT conditions next to Stage 1174 joint clearing and Stage 1173 funding, and
characterises who is constrained.

For a household with wealth `W`, constant income `y`, gross return `R` and discount
`β` (log case), the saving that would satisfy Euler equality `c₁ = β * R * c₀` under
`c₀ + a = W`, `c₁ = R * a + y` is `desiredSaving β R W y = (β * R * W - y) / (R * (1 + β))`.
It is non-positive exactly when `β * R * W ≤ y`: the household would borrow, so the
constraint binds and actual saving is `max 0 (desiredSaving …) = 0`, consumption equal
to wealth in hand (hand-to-mouth). The Euler wedge at zero saving,
`wedge β R W y = 1 / W - β * R / y`, is non-negative exactly on the constrained set.

**Sign correction to the design note.** The design described aggregate saving as
*below* the unconstrained benchmark by the wedge sum. For a constraint `a ≥ 0` the
sign is the other way: the unconstrained (borrowing-allowed) plan saves a negative
amount, so constrained saving `0` is *above* it, and constrained consumption is
*below* the Euler-equality level. `constraint_wedge` and `unconstrained_euler_false`
state the correct signs; imposing Euler equality overstates consumption and
understates saving, not the reverse.

**Supplied:** the wealth and income distribution `(W i, y i)`, the constraint form
`a i t ≥ 0`, prices `(w, r, p)` and the Stage 1174 clearing tuple (conditional
existence in the Stage 1174 pattern; general existence is Stage 1244), claim prices
behind the Stage 1182 allocation. **Derived:** KKT optimality at clearing prices,
the constrained set as a wealth/income threshold, the exact wedge accounting of
aggregate saving, debt-free funding with constraints binding, and recovery of the
Stage 1182 allocation when the wealth floor is high enough that nobody is
constrained. The worker-saving feedback of Stage 1180 and the share dynamics of
Stage 1181 are integrated but not imported here; binding is OPEN and are not imported; incomes and shares enter as
supplied paths, so those citations are deferred.

* `kkt_of_supplied_clearing` (headline): given a Stage 1174 `JointClearing` tuple and, for
  every household, a no-borrowing plan satisfying the Stage 907 KKT conditions
  (Euler inequality, equality where saving is positive), clearing holds, every
  household plan is optimal among no-borrowing plans at every finite horizon
  (Stage 907 `kkt_bound`, end term explicit), the wedge is non-negative everywhere,
  and complementary slackness `b i t * wedge … = 0` holds at every date.
* `constrained_share`: the constrained set is exactly
  `{i | β * R * W i ≤ y i}`; on it actual saving is zero, date-0 consumption at the
  zero plan is wealth in hand, and when `β * R ≤ 1` saving nothing is optimal at
  every horizon (Stage 907 `hand_to_mouth_optimal`).
* `constrained_worker_hand_to_mouth`: the Stage 1128 worker form: under
  `β * R (t+1) * w t ≤ w (t+1)` consuming the wage is optimal among no-borrowing
  plans at every horizon (Stage 1128 `hand_to_mouth_optimal`).
* `constraint_wedge`: aggregate actual saving equals aggregate desired
  (borrowing-allowed) saving plus the sum of shortfalls `max 0 (-desiredSaving …)`;
  on the constrained set each shortfall is the Euler wedge times
  `W i * y i / (R * (1 + β))`, with wedge non-negative. Aggregate saving is above
  the borrowing benchmark, by exactly that sum.
* `no_debt_needed`: with constraints binding, investment is still financed from
  household saving plus retained cash only (Stage 1173 `Funding`,
  `no_external_funds`); there is no debt term to add.
* `relaxation_limit`: if the wealth floor is high enough that `y i ≤ β * R * W i`
  for every household, the constrained set is empty, actual saving equals desired
  saving household by household, and the Stage 1182 interior allocation conclusion
  (return equalisation, split exhausting saving plus retained) is recovered
  (Stage 1182 `allocation_derived`).
* `unconstrained_euler_false` (NEGATIVE): when `β * R * W < y`, no feasible
  no-borrowing plan satisfies Euler equality `c₁ = β * R * c₀`; the
  Euler-equality plan borrows (`desiredSaving < 0`) and consumes strictly more
  than wealth in hand. Any equilibrium claim imposing Euler equality on a
  constrained household is invalid.

**Built on.** Stage 907 (`ConstrainedEuler.cons`, `kkt_bound`,
`hand_to_mouth_optimal`), Stage 1128 (`HandToMouth.hand_to_mouth_optimal`),
Stage 1174 (`JointClearing`), Stage 1173 (`Funding`, `no_external_funds`, via
Stage 1182's imports), Stage 1182 (`allocation_derived`, `portfolioValue`),
Stage 1178 (`euler_crra`, the unconstrained CRRA Euler equality whose log case
the wedge measures deviation from).

**Status: PARTIAL.** Conditional existence in the Stage 1174 pattern: the clearing
tuple and KKT plans are supplied and shown mutually consistent and optimal, not
constructed from primitives; general existence is Stage 1244 and the stationary
state is Stage 1184. Log utility for the wedge accounting (CRRA wedges are the
same construction with `c ^ (-σ)` in place of `1 / c`, not formalised here).
Stages 1180 and 1181 are integrated but not imported here; binding is OPEN, so worker-saving feedback into prices and
share dynamics under constraints are deferred, not claimed.

**Not claimed.** Any equilibrium construction from primitives, any number about a
real economy.
-/

namespace NoBorrowingComputeEquilibrium

open Finset

/-- Euler wedge: marginal utility today less discounted marginal utility tomorrow
(log case). Non-negative exactly when the Euler inequality holds; zero at an
interior (unconstrained) optimum. -/
noncomputable def wedge (β R c₀ c₁ : ℝ) : ℝ := 1 / c₀ - β * R / c₁

/-- Saving that would satisfy Euler equality `c₁ = β * R * c₀` under the budgets
`c₀ + a = W`, `c₁ = R * a + y`. Negative exactly when the household would borrow. -/
noncomputable def desiredSaving (β R W y : ℝ) : ℝ :=
  (β * R * W - y) / (R * (1 + β))

/-- **KKT equilibrium, conditional form.** A Stage 1174 clearing tuple together
with per-household no-borrowing plans satisfying the Stage 907 KKT conditions:
clearing holds, each plan is optimal among no-borrowing plans at every finite
horizon up to the explicit end term, wedges are non-negative, and complementary
slackness holds at every date. -/
theorem kkt_of_supplied_clearing {H κ J : Type*} [Fintype H] [Fintype κ] [Fintype J]
    [DecidableEq J]
    (A α γ K L C w r p cons invG Mh : ℝ) (q a : κ → ℝ)
    (hclear : JointGoodsLabourComputeClearing.JointClearing
      A α γ K L C w r p cons invG Mh q a)
    (β R : ℝ) (hβ : 0 < β) (W : H → ℝ) (g : H → ℕ → ℝ) (b : H → ℕ → ℝ)
    (hkkt : ∀ i, (∀ t, 0 ≤ b i t) ∧
      (∀ t, 0 < ConstrainedEuler.cons R (W i) (g i) (b i) t) ∧
      (∀ t, β * R / ConstrainedEuler.cons R (W i) (g i) (b i) (t + 1)
        ≤ 1 / ConstrainedEuler.cons R (W i) (g i) (b i) t) ∧
      (∀ t, 0 < b i t →
        β * R / ConstrainedEuler.cons R (W i) (g i) (b i) (t + 1)
          = 1 / ConstrainedEuler.cons R (W i) (g i) (b i) t)) :
    JointGoodsLabourComputeClearing.JointClearing
        A α γ K L C w r p cons invG Mh q a ∧
      (∀ i, ∀ dev : ℕ → ℝ, (∀ t, 0 ≤ dev t) →
        (∀ t, 0 < ConstrainedEuler.cons R (W i) (g i) dev t) → ∀ T : ℕ,
        ∑ t ∈ range (T + 1),
            β ^ t * Real.log (ConstrainedEuler.cons R (W i) (g i) dev t) ≤
          ∑ t ∈ range (T + 1),
              β ^ t * Real.log (ConstrainedEuler.cons R (W i) (g i) (b i) t)
            + β ^ T * b i T
              / ConstrainedEuler.cons R (W i) (g i) (b i) T) ∧
      (∀ i t, 0 ≤ wedge β R
          (ConstrainedEuler.cons R (W i) (g i) (b i) t)
          (ConstrainedEuler.cons R (W i) (g i) (b i) (t + 1)) ∧
        b i t * wedge β R
          (ConstrainedEuler.cons R (W i) (g i) (b i) t)
          (ConstrainedEuler.cons R (W i) (g i) (b i) (t + 1)) = 0) := by
  refine ⟨hclear, fun i dev hdev hcons T => ?_, fun i t => ?_⟩
  · exact ConstrainedEuler.kkt_bound β R (W i) (g i) dev (b i) hβ
      (hkkt i).1 hdev (hkkt i).2.1 hcons (hkkt i).2.2.1 (hkkt i).2.2.2 T
  · have heu := (hkkt i).2.2.1 t
    have hwedge : 0 ≤ wedge β R
        (ConstrainedEuler.cons R (W i) (g i) (b i) t)
        (ConstrainedEuler.cons R (W i) (g i) (b i) (t + 1)) := by
      unfold wedge
      linarith
    refine ⟨hwedge, ?_⟩
    rcases ((hkkt i).1 t).lt_or_eq with hpos | hzero
    · have hslack := (hkkt i).2.2.2 t hpos
      unfold wedge
      rw [← hslack]
      ring
    · rw [← hzero]
      ring

/-- **The constrained set is a wealth/income threshold.** Desired saving is
non-positive exactly when `β * R * W i ≤ y i`; there actual saving is zero,
date-0 consumption at the zero plan is wealth in hand, and under `β * R ≤ 1`
saving nothing is optimal at every horizon (Stage 907). -/
theorem constrained_share {H : Type*} [Fintype H]
    (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) (W y : H → ℝ)
    (hW : ∀ i, 0 < W i) (hy : ∀ i, 0 < y i) :
    {i | desiredSaving β R (W i) (y i) ≤ 0} = {i | β * R * W i ≤ y i} ∧
      ∀ i, β * R * W i ≤ y i →
        max 0 (desiredSaving β R (W i) (y i)) = 0 ∧
        ConstrainedEuler.cons R (W i) (fun _ => y i) (fun _ => 0) 0 = W i ∧
        (β * R * W i < y i →
          ¬ ((W i) ^ (-(1 : ℝ)) = β * R * (y i) ^ (-(1 : ℝ)))) ∧
        (β * R ≤ 1 → ∀ dev : ℕ → ℝ, (∀ t, 0 ≤ dev t) →
          (∀ t, 0 < ConstrainedEuler.cons R (W i) (fun _ => y i) dev t) →
          ∀ T : ℕ,
          ∑ t ∈ range (T + 1),
              β ^ t * Real.log
                (ConstrainedEuler.cons R (W i) (fun _ => y i) dev t) ≤
            ∑ t ∈ range (T + 1),
              β ^ t * Real.log
                (ConstrainedEuler.cons R (W i) (fun _ => y i) (fun _ => 0) t)) := by
  have hden : 0 < R * (1 + β) := mul_pos hR (by linarith)
  have hiff : ∀ i, desiredSaving β R (W i) (y i) ≤ 0 ↔ β * R * W i ≤ y i := by
    intro i
    unfold desiredSaving
    rw [div_le_iff₀ hden]
    constructor <;> intro h <;> nlinarith
  refine ⟨Set.ext fun i => hiff i, fun i hi => ?_⟩
  refine ⟨max_eq_left ((hiff i).2 hi), ?_, ?_,
    fun hβR dev hdev hcons T => ?_⟩
  · rw [ConstrainedEuler.cons_zero]
    ring
  · intro hstrict heq
    have hgrowth := (CRRAComputeHouseholds.euler_crra (σ := 1) (β := β)
      (R := R) (x := W i) (y := y i) one_pos hβ hR (hW i) (hy i)).1 heq
    simp at hgrowth
    linarith
  · exact ConstrainedEuler.hand_to_mouth_optimal β R (W i) (fun _ => y i) dev
      hβ (hW i) (fun _ => hy i) hi
      (fun _ => by nlinarith [hy i]) hdev hcons T

/-- **The constrained worker consumes the wage.** Stage 1128 form: under
`β * R (t+1) * w t ≤ w (t+1)` at every date, consuming the wage is optimal among
all no-borrowing plans at every horizon. -/
theorem constrained_worker_hand_to_mouth (β : ℝ) (R w a c : ℕ → ℝ)
    (hβ : 0 < β) (hR : ∀ t, 0 < R t) (hw : ∀ t, 0 < w t)
    (ha0 : a 0 = w 0)
    (ha : ∀ t, a (t + 1) = R (t + 1) * (a t - c t) + w (t + 1))
    (hc : ∀ t, 0 < c t) (hnb : ∀ t, c t ≤ a t)
    (hcond : ∀ t, β * R (t + 1) * w t ≤ w (t + 1)) (n : ℕ) :
    ∑ t ∈ range n, β ^ t * (Real.log (c t) - Real.log (w t)) ≤ 0 :=
  HandToMouth.hand_to_mouth_optimal (β := β) (R := R) (w := w) (a := a)
    (c := c) hβ hR hw ha0 ha hc hnb hcond n

/-- **Wedge accounting of aggregate saving.** Actual saving `max 0 desired`
exceeds desired (borrowing-allowed) saving in aggregate by exactly the sum of
shortfalls; on the constrained set each shortfall is the Euler wedge at zero
saving times `W i * y i / (R * (1 + β))`, wedge non-negative. -/
theorem constraint_wedge {H : Type*} [Fintype H]
    (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) (W y : H → ℝ)
    (hW : ∀ i, 0 < W i) (hy : ∀ i, 0 < y i) :
    (∑ i, max 0 (desiredSaving β R (W i) (y i)))
      = (∑ i, desiredSaving β R (W i) (y i))
        + ∑ i, max 0 (-desiredSaving β R (W i) (y i)) ∧
      (∑ i, desiredSaving β R (W i) (y i))
        ≤ ∑ i, max 0 (desiredSaving β R (W i) (y i)) ∧
      ∀ i, β * R * W i ≤ y i →
        0 ≤ wedge β R (W i) (y i) ∧
        max 0 (-desiredSaving β R (W i) (y i))
          = wedge β R (W i) (y i) * (W i * y i / (R * (1 + β))) := by
  have hden : 0 < R * (1 + β) := mul_pos hR (by linarith)
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      rcases le_or_gt 0 (desiredSaving β R (W i) (y i)) with h | h
      · rw [max_eq_right h, max_eq_left (by linarith : -desiredSaving β R (W i) (y i) ≤ 0)]
        ring
      · rw [max_eq_left h.le, max_eq_right (by linarith : (0:ℝ) ≤ -desiredSaving β R (W i) (y i))]
        ring
  · exact sum_le_sum fun i _ => le_max_right 0 _
  · have hdes : desiredSaving β R (W i) (y i) ≤ 0 := by
      unfold desiredSaving
      rw [div_le_iff₀ hden]
      nlinarith
    have hwedge : 0 ≤ wedge β R (W i) (y i) := by
      unfold wedge
      rw [sub_nonneg, div_le_div_iff₀ (hy i) (hW i)]
      nlinarith [hi]
    refine ⟨hwedge, ?_⟩
    rw [max_eq_right (by linarith : (0:ℝ) ≤ -desiredSaving β R (W i) (y i))]
    unfold desiredSaving wedge
    field_simp [(hW i).ne', (hy i).ne', hR.ne',
      (show (1 : ℝ) + β ≠ 0 by linarith)]
    ring

/-- **No debt is needed.** With no-borrowing constraints binding, funded
investment still equals household saving plus retained cash, with saving the sum
of non-negative household saving; there is no external or debt term
(Stage 1173). -/
theorem no_debt_needed {H : Type*} [Fintype H]
    (a : H → ℝ) (_ha : ∀ i, 0 ≤ a i)
    {retained invGoods invComputeCash : ℝ}
    (hfund : FirmComputeInvestmentFunding.Funding (∑ i, a i) retained
      invGoods invComputeCash)
    (hgoods : 0 ≤ invGoods) (hcompute : 0 ≤ invComputeCash) :
    invGoods + invComputeCash = (∑ i, a i) + retained ∧
      invGoods + invComputeCash ≤ (∑ i, a i) + retained ∧
      ((∑ i, a i) = 0 → retained = 0 → invGoods = 0 ∧ invComputeCash = 0) := by
  have h := FirmComputeInvestmentFunding.no_external_funds
    (savings := ∑ i, a i) (retained := retained) (invGoods := invGoods)
    (invComputeCash := invComputeCash) hfund hgoods hcompute
  exact ⟨hfund.identity, h.1, h.2⟩

/-- **Relaxation limit.** When the wealth floor is high enough that nobody is
constrained, actual saving equals desired saving for every household, and the
Stage 1182 interior allocation conclusion is recovered: return equalisation and
the split exhausting saving plus retained. -/
theorem relaxation_limit {H : Type*} [Fintype H]
    (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) (W y : H → ℝ)
    (hfloor : ∀ i, y i ≤ β * R * W i)
    {Rg Rc savings retained g c : ℝ}
    (hfund : FirmComputeInvestmentFunding.Funding savings retained g c)
    (hg : 0 < g) (hc : 0 < c) (hden : savings + retained ≠ 0)
    (hopt : ∀ z, 0 ≤ z → z ≤ g + c →
      HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc (g + c) z
        ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc (g + c) g) :
    (∀ i, max 0 (desiredSaving β R (W i) (y i))
        = desiredSaving β R (W i) (y i)) ∧
      {i | desiredSaving β R (W i) (y i) < 0} = ∅ ∧
      Rg = Rc ∧ g + c = savings + retained ∧
      g / (savings + retained) + c / (savings + retained) = 1 := by
  have hden' : 0 < R * (1 + β) := mul_pos hR (by linarith)
  have hdes : ∀ i, 0 ≤ desiredSaving β R (W i) (y i) := by
    intro i
    unfold desiredSaving
    rw [le_div_iff₀ hden']
    nlinarith [hfloor i]
  have halloc := HouseholdPortfolioComputeEquilibrium.allocation_derived
    (Rg := Rg) (Rc := Rc) (savings := savings) (retained := retained)
    (g := g) (c := c) hfund hg hc hden hopt
  exact ⟨fun i => max_eq_right (hdes i),
    Set.eq_empty_iff_forall_notMem.2 fun i hi => not_lt.2 (hdes i) hi,
    halloc.1, halloc.2.1, halloc.2.2.1⟩

/-- **NEGATIVE: Euler equality is false for a constrained household.** When
`β * R * W < y`, no feasible no-borrowing plan satisfies `c₁ = β * R * c₀`; the
Euler-equality plan borrows and consumes strictly more than wealth in hand.
Imposing equality overstates consumption and understates saving. -/
theorem unconstrained_euler_false (β R W y c₀ c₁ a : ℝ)
    (hβ : 0 < β) (hR : 0 < R) (_hW : 0 < W) (_hy : 0 < y)
    (hbind : β * R * W < y) :
    desiredSaving β R W y < 0 ∧ W < W - desiredSaving β R W y ∧
      ¬ (c₀ + a = W ∧ c₁ = R * a + y ∧ 0 ≤ a ∧ c₁ = β * R * c₀) := by
  have hden : 0 < R * (1 + β) := mul_pos hR (by linarith)
  have hdes : desiredSaving β R W y < 0 := by
    unfold desiredSaving
    rw [div_lt_iff₀ hden]
    nlinarith
  refine ⟨hdes, by linarith, fun ⟨h0, h1, ha, heu⟩ => ?_⟩
  have hc0 : c₀ ≤ W := by linarith
  have hc1 : y ≤ c₁ := by nlinarith [mul_nonneg hR.le ha]
  nlinarith [mul_le_mul_of_nonneg_left hc0 (mul_pos hβ hR).le]

end NoBorrowingComputeEquilibrium

#print axioms NoBorrowingComputeEquilibrium.wedge
#print axioms NoBorrowingComputeEquilibrium.desiredSaving
#print axioms NoBorrowingComputeEquilibrium.kkt_of_supplied_clearing
#print axioms NoBorrowingComputeEquilibrium.constrained_share
#print axioms NoBorrowingComputeEquilibrium.constrained_worker_hand_to_mouth
#print axioms NoBorrowingComputeEquilibrium.constraint_wedge
#print axioms NoBorrowingComputeEquilibrium.no_debt_needed
#print axioms NoBorrowingComputeEquilibrium.relaxation_limit
#print axioms NoBorrowingComputeEquilibrium.unconstrained_euler_false
