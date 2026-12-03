import Lifecycle
import Restructuring

/-! Stage 538 (draft): escrow and wind-down inside one period's accounts.

Stage 530 has the steps of a period (deposit, release, spend, settle). Stage 529 has the wind-down of a failed firm.
Here a failed project's remaining firm cash is wound down inside stage 530's accounts: outside claims are paid
into the expense bucket `x` (suppliers, workers), and the rest goes to households by ownership share.

(i) `wind_total`: winding down keeps the period total `∑h + ∑e + f + x`.
(ii) `wind_ok`: winding down keeps every balance nonnegative.
(iii) `fail_total`: a period that ends in wind-down keeps the total (no revenue, nothing created or lost).
(iv) `success_total`: a period that ends in settlement raises the total by exactly the revenue (stage 530).
(v) `owners_last`: in a wind-down where assets fall short of claims, households receive nothing back.

Status: PROVED at the level of the period accounts. Stage 543 (`CycleEmbed`) embeds the settle step into stage
524's equilibrium; the wind-down branch needs project failure in stage 524 and remains OPEN. -/
noncomputable section
open scoped BigOperators

namespace CycleLifecycle
open Lifecycle Restructuring

variable {H I : Type*} [Fintype H] [Fintype I]

/-- Wind down the firm: claims `c` go to the expense bucket, the rest to households by shares `σ`. -/
def wind (c : I → ℝ) (σ : H → ℝ) (s : St H) : St H :=
  { h := fun i => s.h i + own s.f c σ i, e := s.e, f := 0, x := s.x + ∑ i, pay s.f c i }

/-- (i) Winding down keeps the total. -/
theorem wind_total {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) {σ : H → ℝ} (hσ : ∑ i, σ i = 1) {s : St H}
    (hf : 0 ≤ s.f) : total (wind c σ s) = total s := by
  have hp := paid_sum hf hc hσ
  unfold total wind
  simp only [Finset.sum_add_distrib]
  linarith

omit [Fintype H] in
/-- (ii) Winding down keeps balances nonnegative. -/
theorem wind_ok {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) {σ : H → ℝ} (hσ : ∀ i, 0 ≤ σ i) {s : St H}
    (hs : Ok s) : Ok (wind c σ s) := by
  obtain ⟨hpay, hown⟩ := limited hs.2.2.1 hc hσ
  exact ⟨fun i => add_nonneg (hs.1 i) (hown i), hs.2.1, le_rfl,
    add_nonneg hs.2.2.2 (Finset.sum_nonneg fun i _ => hpay i)⟩

/-- (iii) A failed period keeps the total. -/
theorem fail_total {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) {σ : H → ℝ} (hσ : ∑ i, σ i = 1) (d : H → ℝ)
    {q : ℝ} {s : St H} (hf : 0 ≤ (spend q (release true (deposit d s))).f) :
    total (wind c σ (spend q (release true (deposit d s)))) = total s := by
  rw [wind_total hc hσ hf, spend_conserves, release_conserves, deposit_conserves]

/-- (iv) A successful period raises the total by the revenue. -/
theorem success_total {σ : H → ℝ} (hσ : ∑ i, σ i = 1) (d : H → ℝ) (q r : ℝ) (s : St H) :
    total (settle σ r (spend q (release true (deposit d s)))) = total s + r :=
  cycle_total hσ d true q r s

omit [Fintype H] in
/-- (v) Households get nothing back when assets fall short of claims. -/
theorem owners_last {c : I → ℝ} {σ : H → ℝ} {s : St H} (h : s.f < C c) (i : H) :
    (wind c σ s).h i = s.h i := by
  simp only [wind, claims_first i h, add_zero]

end CycleLifecycle

end

#print axioms CycleLifecycle.wind_total
#print axioms CycleLifecycle.wind_ok
#print axioms CycleLifecycle.fail_total
#print axioms CycleLifecycle.owners_last
