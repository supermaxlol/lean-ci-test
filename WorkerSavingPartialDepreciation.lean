/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WorkerSaving
import HandToMouth
import ConstrainedEuler
import PartialDepreciationHouseholdSaving
import FirmComputeInvestmentFunding
import ComputeAugmentedProduction

/-!
Status: PARTIAL. Worker saving amount is a free real in the feedback headline. Finance identities are conditional. Optimal worker saving feedback is not derived.
# Worker saving under partial depreciation (Stage 1180)

Stage 1124 derived a worker's optimal saving rule for a supplied wage path
and a supplied return path, and Stage 1128 showed consuming the wage is
optimal when the wage grows at least at `β * R`; neither fed the saving
back into the economy. Stage 1177 made the household return
state-dependent under partial depreciation, `1 - δ + rentC A α γ K L C`,
and Stage 1173 wrote the funding identity investment must satisfy. This
stage states a conditional accounting identity for workers: the wage is Stage 1167's `wageC` read
off the state path, the return is Stage 1177's `grossReturn` read off the
same path, worker saving is a named part of the saving term in Stage
1173's funding identity, and goods capital next date is surviving capital
plus the goods investment that identity funds. No wage path is supplied.

**Supplied:** `A α γ δ β`, labour and compute paths `L C`, initial worker
wealth and shares, operator budgets. **Derived:** wage path, return path,
worker policy, accumulation threshold, the feedback from worker saving to
next date's capital and wage.

* `wagePath`, `retPath`: the wage at date `t` is `wageC` at the date-`t`
  state; `retPath (t + 1)` is Stage 1177's `grossReturn` at the date-`t`
  state, matching the `R (t + 1)` indexing of Stages 1124 and 1128.
* `worker_policy`: under the no-borrowing constraint `b t ≥ 0`, a saving
  plan satisfying the constrained Euler inequality, with equality
  wherever saving is positive, is optimal (Stage `ConstrainedEuler`
  `kkt_optimal`); consumption growth is at least `β * R` everywhere and
  exactly `β * R` where the worker actually saves. Euler where interior,
  hand-to-mouth pressure where constrained.
* `saving_feedback` (headline): with aggregate saving split as owner
  saving plus worker saving, Stage 1173's `funding_identity` gives goods
  plus compute investment equal to owner saving plus worker saving plus
  retained operator cash, goods capital next date is `(1 - δ) * K t`
  plus that goods investment, and the wage bill at each date is the
  labour share `(1 - α - γ) * Y` of compute-augmented output (Stage 1167
  `factor_shares`). Worker saving moves next date's capital, and next
  date's wage is read off that capital: the loop Stage 1124 left open.
* `accumulation_threshold`: at a constant state with return `Rc > 1` and
  wage `wc`, a worker holding only the wage carries a positive amount
  exactly when `1 < β * Rc`, carries nothing exactly when `β * Rc = 1`,
  and would borrow exactly when `β * Rc < 1` (Stage 1124
  `constant_saves_iff`); the hand-to-mouth condition of Stage 1128 is
  exactly `β * Rc ≤ 1` (`constant_case`). One threshold, three regimes.
* `hand_to_mouth_optimal_path`: along the state path, if
  `β * retPath (t + 1) * wagePath t ≤ wagePath (t + 1)` at every date,
  consuming the wage is optimal among no-borrowing plans (Stage 1128
  `hand_to_mouth_optimal` with the wage and return now read off the
  state, not supplied).
* `worker_share_positive`: above the threshold: a worker holding only
  the wage with `(1 - β) * H t < β * w t`, `H t` the value of future
  wages: the optimal rule carries a positive amount, next date's wealth
  exceeds next date's wage, and the carried share of next date's capital
  is positive. Contrast Stage 1130 `worker_owns_nothing` (no saving
  margin at all: capital allocated by initial shares only) and Stage A2
  `no_wage_only_type` (issuance form: a wage-only type cannot persist
  under the stationary issuance rule). Three distinct mechanisms: here
  the worker buys in by saving, there the allocation or the issuance
  rule decides.
* `stationary_worker_state`: at a constant wage with `β * R ≤ 1` the
  stationary worker state is explicit: wealth `wc`, consumption `wc`,
  saving nothing: and no feasible plan beats it on any finite horizon
  (Stage `ConstrainedEuler` `constant_grant_hand_to_mouth`); at
  `β * R = 1` the unconstrained rule also carries exactly nothing, so
  the constraint stops binding at the threshold. Binding this state to
  Stage 1184's stationary state is left to that stage.
* `ownership_not_insurance` (NEGATIVE): worker saving does not insure
  wage risk. Hand-to-mouth consumption is the wage itself, so it moves
  one-for-one with the wage; and below the threshold the unconstrained
  optimum consumes `(1 - β) * (w + H)`, strictly more than the wage,
  financing the difference with debt this economy does not supply
  (Stage 1124 `borrowing_needed`). The constrained optimum is strictly
  worse in consumption terms, by the signed gap `(1 - β) * H - β * w`.
  The stochastic form is Stage 1193.

**Built on.** Stage 1124 (`saves_iff`, `constant_saves_iff`,
`borrowing_needed`, `no_borrowing_optimal`: supplied paths there, state
paths here), Stage 1128 (`hand_to_mouth_optimal`, `constant_case`),
Stage `ConstrainedEuler` (`kkt_optimal`, `constant_grant_hand_to_mouth`),
Stage 1177 (`grossReturn`), Stage 1173 (`funding_identity`, `Funding`),
Stage 1167 (`wageC`, `Y`, `factor_shares`).

**Status: PARTIAL.** The policy, threshold and feedback are proved for
the stated economy, but labour and compute paths are still supplied
(Stages 1179, 1174), the KKT policy is stated at a constant return `R`
with the dated return entering through `hand_to_mouth_optimal_path` and
the threshold, initial worker wealth and shares are supplied not
derived (Stages 1181–1182 endogenise the distribution), and the
stationary worker state is the hand-to-mouth one: above the threshold
worker wealth grows and no finite stationary worker state is claimed
here.

**Not claimed.** Any number about a real economy.
-/

namespace WorkerSavingPartialDepreciation

open scoped BigOperators
open Finset Filter Topology

/-- The wage path read off the state path: Stage 1167's `wageC` at each
date's capital, labour and compute. Not supplied. -/
noncomputable def wagePath (A α γ : ℝ) (K L C : ℕ → ℝ) (t : ℕ) : ℝ :=
  ComputeAugmentedProduction.wageC A α γ (K t) (L t) (C t)

/-- The return path read off the state path, indexed as Stages 1124 and
1128 index it: `retPath (t + 1)` is Stage 1177's gross return at the
date-`t` state, surviving capital `1 - δ` plus the compute-augmented
rent. -/
noncomputable def retPath (A α γ δ : ℝ) (K L C : ℕ → ℝ) (s : ℕ) : ℝ :=
  PartialDepreciationHouseholdSaving.grossReturn A α γ δ
    (K (s - 1)) (L (s - 1)) (C (s - 1))

/-- **The worker policy, KKT form.** A no-borrowing saving plan `b`
whose consumption satisfies the constrained Euler inequality, with
equality wherever saving is positive, is optimal against every feasible
plan `a` (Stage `ConstrainedEuler` `kkt_optimal`, wage path read off the
state). Consumption grows at least at `β * R` at every date and exactly
at `β * R` where the worker saves: Euler where interior, the constraint
binding where not. -/
theorem worker_policy {A α γ β R W0 : ℝ} {K L C : ℕ → ℝ} {a b : ℕ → ℝ}
    (hβ : 0 < β) (hb : ∀ t, 0 ≤ b t) (ha : ∀ t, 0 ≤ a t)
    (hcb : ∀ t, 0 < ConstrainedEuler.cons R W0 (wagePath A α γ K L C) b t)
    (hca : ∀ t, 0 < ConstrainedEuler.cons R W0 (wagePath A α γ K L C) a t)
    (heu : ∀ t, β * R
        / ConstrainedEuler.cons R W0 (wagePath A α γ K L C) b (t + 1)
      ≤ 1 / ConstrainedEuler.cons R W0 (wagePath A α γ K L C) b t)
    (hslack : ∀ t, 0 < b t → β * R
        / ConstrainedEuler.cons R W0 (wagePath A α γ K L C) b (t + 1)
      = 1 / ConstrainedEuler.cons R W0 (wagePath A α γ K L C) b t)
    (U V : ℝ)
    (hU : Tendsto (fun T : ℕ => ∑ t ∈ range T, β ^ t
        * Real.log (ConstrainedEuler.cons R W0 (wagePath A α γ K L C) a t))
      atTop (𝓝 U))
    (hV : Tendsto (fun T : ℕ => ∑ t ∈ range T, β ^ t
        * Real.log (ConstrainedEuler.cons R W0 (wagePath A α γ K L C) b t))
      atTop (𝓝 V))
    (hend : Tendsto (fun T : ℕ => β ^ T * b T
        / ConstrainedEuler.cons R W0 (wagePath A α γ K L C) b T)
      atTop (𝓝 0)) :
    U ≤ V
      ∧ (∀ t, β * R
          * ConstrainedEuler.cons R W0 (wagePath A α γ K L C) b t
        ≤ ConstrainedEuler.cons R W0 (wagePath A α γ K L C) b (t + 1))
      ∧ (∀ t, 0 < b t →
          ConstrainedEuler.cons R W0 (wagePath A α γ K L C) b (t + 1)
            = β * R
              * ConstrainedEuler.cons R W0 (wagePath A α γ K L C) b t) := by
  refine ⟨ConstrainedEuler.kkt_optimal β R W0 (wagePath A α γ K L C) a b
    hβ hb ha hcb hca heu hslack U V hU hV hend, fun t => ?_, fun t ht => ?_⟩
  · have h := heu t
    rw [div_le_div_iff₀ (hcb (t + 1)) (hcb t), one_mul] at h
    linarith [h]
  · have h := hslack t ht
    rw [div_eq_div_iff (hcb (t + 1)).ne' (hcb t).ne', one_mul] at h
    linarith [h]

/-- **Saving feedback (headline).** Aggregate saving split as owner
saving plus worker saving enters Stage 1173's funding identity: goods
plus compute investment equals owner saving plus worker saving plus
retained operator cash, with no external term. Goods capital next date
is surviving capital `(1 - δ) * K t` plus the goods investment so
funded, and the wage bill is the labour share of compute-augmented
output. Worker saving therefore moves next date's capital, and next
date's wage is `wageC` read off that capital: the feedback Stage 1124
left open, closed. -/
theorem saving_feedback {J : Type*} [Fintype J]
    (b : J → ComputeFirmBudgetPath.Budget) (t : ℕ)
    {A α γ δ ownerSaving workerSaving invGoods invComputeCash : ℝ}
    {K L C : ℕ → ℝ}
    (hfin : (∑ j, (b j).financeIn t)
      = (ownerSaving + workerSaving) - invGoods)
    (hcash : (∑ j, (b j).cash (t + 1)) = ∑ j, (b j).cash t)
    (hcapex : (∑ j, (b j).capex t) = invComputeCash)
    (hsav : 0 ≤ ownerSaving + workerSaving)
    (hret : 0 ≤ ∑ j, FirmComputeInvestmentFunding.retainedOf (b j) t)
    (hK : K (t + 1) = (1 - δ) * K t + invGoods)
    (hKt : 0 < K t) (hLt : 0 < L t) (hCt : 0 < C t) :
    FirmComputeInvestmentFunding.Funding (ownerSaving + workerSaving)
        (∑ j, FirmComputeInvestmentFunding.retainedOf (b j) t)
        invGoods invComputeCash
      ∧ invGoods + invComputeCash
        = ownerSaving + workerSaving
          + ∑ j, FirmComputeInvestmentFunding.retainedOf (b j) t
      ∧ K (t + 1) = (1 - δ) * K t
          + (ownerSaving + workerSaving
            + ∑ j, FirmComputeInvestmentFunding.retainedOf (b j) t
            - invComputeCash)
      ∧ wagePath A α γ K L C t * L t
        = (1 - α - γ) * ComputeAugmentedProduction.Y A α γ (K t) (L t) (C t)
      ∧ wagePath A α γ K L C (t + 1)
        = ComputeAugmentedProduction.wageC A α γ (K (t + 1)) (L (t + 1))
            (C (t + 1)) := by
  obtain ⟨hfund, hid⟩ := FirmComputeInvestmentFunding.funding_identity
    (J := J) b t (savings := ownerSaving + workerSaving)
    (invGoods := invGoods) (invComputeCash := invComputeCash)
    hfin hcash hcapex hsav hret
  refine ⟨hfund, by linarith [hid], by linarith [hK, hid], ?_, rfl⟩
  unfold wagePath
  exact (ComputeAugmentedProduction.factor_shares A α γ (K t) (L t) (C t)
    hKt hLt hCt).2.1

/-- **The accumulation threshold.** At a constant state with return
`Rc > 1` and wage `wc > 0`, a worker holding only the wage carries a
positive amount exactly when `1 < β * Rc`, carries nothing exactly when
`β * Rc = 1`, and would borrow exactly when `β * Rc < 1` (Stage 1124
`constant_saves_iff`, human capital `wc / (Rc - 1)`); Stage 1128's
hand-to-mouth condition `β * Rc * wc ≤ wc` is exactly `β * Rc ≤ 1`
(`constant_case`). Below the threshold hand-to-mouth is optimal, above
it the worker accumulates. -/
theorem accumulation_threshold {β Rc wc : ℝ} (hR : 1 < Rc) (hw : 0 < wc) :
    (0 < wc - (1 - β) * (wc + wc / (Rc - 1)) ↔ 1 < β * Rc)
      ∧ (wc - (1 - β) * (wc + wc / (Rc - 1)) = 0 ↔ β * Rc = 1)
      ∧ (wc - (1 - β) * (wc + wc / (Rc - 1)) < 0 ↔ β * Rc < 1)
      ∧ (β * Rc * wc ≤ wc ↔ β * Rc ≤ 1) := by
  obtain ⟨_, hpos, hzero, hneg⟩ := WorkerSaving.constant_saves_iff
    (β := β) (Rc := Rc) (wc := wc) hR hw
  exact ⟨hpos, hzero, hneg,
    HandToMouth.constant_case (β := β) (Rc := Rc) (wc := wc) hw⟩

/-- **Hand-to-mouth along the state path.** If at every date the wage
grows at least at `β` times the dated gross return,
`β * retPath (t + 1) * wagePath t ≤ wagePath (t + 1)`, with wage and
return read off the state path, then consuming the wage is optimal
among no-borrowing plans (Stage 1128 `hand_to_mouth_optimal`). The wage
path is derived from capital, labour and compute, not supplied. -/
theorem hand_to_mouth_optimal_path {A α γ β δ : ℝ} {K L C a c : ℕ → ℝ}
    (hβ : 0 < β)
    (hR : ∀ t, 0 < retPath A α γ δ K L C t)
    (hw : ∀ t, 0 < wagePath A α γ K L C t)
    (ha0 : a 0 = wagePath A α γ K L C 0)
    (ha : ∀ t, a (t + 1) = retPath A α γ δ K L C (t + 1) * (a t - c t)
      + wagePath A α γ K L C (t + 1))
    (hc : ∀ t, 0 < c t) (hnb : ∀ t, c t ≤ a t)
    (hcond : ∀ t, β * retPath A α γ δ K L C (t + 1)
        * wagePath A α γ K L C t
      ≤ wagePath A α γ K L C (t + 1))
    (n : ℕ) :
    ∑ t ∈ range n, β ^ t
        * (Real.log (c t) - Real.log (wagePath A α γ K L C t)) ≤ 0 :=
  HandToMouth.hand_to_mouth_optimal (β := β)
    (R := retPath A α γ δ K L C) (w := wagePath A α γ K L C)
    (a := a) (c := c) hβ hR hw ha0 ha hc hnb hcond n

/-- **Above the threshold the worker buys in, in finite time.** A worker
holding only the wage at date `t`, with value of future wages `H t`
satisfying `(1 - β) * H t < β * w t`, carries a positive amount under
the optimal rule (Stage 1124 `saves_iff`), so next date's wealth exceeds
next date's wage and the carried share of next date's capital is
positive. One date suffices. Contrast Stage 1130 `worker_owns_nothing`,
where there is no saving margin, and Stage A2 `no_wage_only_type`,
where the issuance rule excludes the wage-only type: here accumulation
is the worker's own saving decision. -/
theorem worker_share_positive {β : ℝ} {R w H a c K : ℕ → ℝ} {t : ℕ}
    (hR : 0 < R (t + 1)) (hK : 0 < K (t + 1))
    (hat : a t = w t)
    (hrule : c t = (1 - β) * (w t + H t))
    (ha : a (t + 1) = R (t + 1) * (a t - c t) + w (t + 1))
    (habove : (1 - β) * H t < β * w t) :
    0 < a t - c t
      ∧ w (t + 1) < a (t + 1)
      ∧ 0 < (a (t + 1) - w (t + 1)) / K (t + 1) := by
  have hcarry : 0 < a t - c t := by
    rw [hat, hrule]
    exact (WorkerSaving.saves_iff β (w t) (H t)).2 habove
  have hexcess : w (t + 1) < a (t + 1) := by
    rw [ha]
    have := mul_pos hR hcarry
    linarith
  exact ⟨hcarry, hexcess, div_pos (by linarith) hK⟩

/-- **The stationary worker state.** At a constant wage `wc > 0` with
`β * R ≤ 1`, the stationary worker state is explicit: wealth `wc`,
consumption `wc`, saving nothing at every date, and no feasible plan
beats it on any finite horizon (Stage `ConstrainedEuler`
`constant_grant_hand_to_mouth`). At the threshold `β * R = 1` the
unconstrained rule of Stage 1124 also carries exactly nothing
(`constant_saves_iff`), so the no-borrowing constraint stops binding
exactly where accumulation starts. Binding to Stage 1184's stationary
state is that stage's work. -/
theorem stationary_worker_state {β R wc : ℝ} {a : ℕ → ℝ}
    (hβ : 0 < β) (hβR : β * R ≤ 1) (hw : 0 < wc)
    (ha : ∀ t, 0 ≤ a t)
    (hca : ∀ t, 0 < ConstrainedEuler.cons R wc (fun _ => wc) a t)
    (T : ℕ) :
    (∑ t ∈ range (T + 1), β ^ t
        * Real.log (ConstrainedEuler.cons R wc (fun _ => wc) a t)
      ≤ ∑ t ∈ range (T + 1), β ^ t * Real.log wc)
      ∧ (∀ t, ConstrainedEuler.cons R wc (fun _ => wc) (fun _ => 0) t
          = wc)
      ∧ (1 < R → β * R = 1 →
          wc - (1 - β) * (wc + wc / (R - 1)) = 0) := by
  refine ⟨ConstrainedEuler.constant_grant_hand_to_mouth β R wc a hβ hβR
    hw ha hca T, fun t => ?_, fun hR hthr => ?_⟩
  · cases t with
    | zero => simp [ConstrainedEuler.cons_zero]
    | succ t => simp [ConstrainedEuler.cons_succ]
  · obtain ⟨_, _, hzero, _⟩ := WorkerSaving.constant_saves_iff
      (β := β) (Rc := R) (wc := wc) hR hw
    exact hzero.2 hthr

/-- **NEGATIVE: ownership does not insure the wage.** Hand-to-mouth
consumption is the wage itself, so when the wage moves, optimal
constrained consumption moves with it one-for-one; accumulating a share
does not stabilise consumption against wage movements in this
deterministic form (the stochastic form is Stage 1193). And below the
threshold, `(1 - β) * H` above `β * w`, the unconstrained optimum
consumes `(1 - β) * (w + H)`, strictly more than the wage, carrying a
negative amount: debt this economy does not supply (Stage 1124
`borrowing_needed`). The constrained optimum's consumption falls short
of the unconstrained one by the signed gap `(1 - β) * H - β * w > 0`. -/
theorem ownership_not_insurance {β w H : ℝ} {cw cc : ℕ → ℝ} {s t : ℕ}
    (hbelow : β * w < (1 - β) * H)
    (hhtm : ∀ u, cc u = cw u) (hmove : cw s ≠ cw t) :
    w - (1 - β) * (w + H) < 0
      ∧ (1 - β) * (w + H) - w = (1 - β) * H - β * w
      ∧ 0 < (1 - β) * H - β * w
      ∧ cc s ≠ cc t := by
  refine ⟨WorkerSaving.borrowing_needed (β := β) (w := w) (H := H) hbelow,
    by ring, by linarith, by rw [hhtm s, hhtm t]; exact hmove⟩

end WorkerSavingPartialDepreciation

#print axioms WorkerSavingPartialDepreciation.wagePath
#print axioms WorkerSavingPartialDepreciation.retPath
#print axioms WorkerSavingPartialDepreciation.worker_policy
#print axioms WorkerSavingPartialDepreciation.saving_feedback
#print axioms WorkerSavingPartialDepreciation.accumulation_threshold
#print axioms WorkerSavingPartialDepreciation.hand_to_mouth_optimal_path
#print axioms WorkerSavingPartialDepreciation.worker_share_positive
#print axioms WorkerSavingPartialDepreciation.stationary_worker_state
#print axioms WorkerSavingPartialDepreciation.ownership_not_insurance
