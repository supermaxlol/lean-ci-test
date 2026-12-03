import Mathlib

/-! Stage 530 (draft): the steps inside one period, with escrow.

State within a period: household cash `h`, escrow `e`, firm cash `f`, paid-out expenses `x` (held by suppliers and
workers). Steps:
1. `deposit d`: households move `d i` into escrow.
2. `release`: if the project's condition holds, escrow moves to the firm; otherwise it is refunded.
3. `spend q`: the firm pays expenses `q ≤ f`.
4. `settle r`: revenue `r ≥ 0` arrives from outside and, with what is left in the firm, is paid back to households
   by shares `σ`.

(i) `deposit_conserves`, `release_conserves`, `spend_conserves`: steps 1–3 keep the total `∑h + e + f + x`.
(ii) `settle_total`: step 4 raises the total by exactly the revenue `r`.
(iii) `refund_exact`: if the condition fails, each household gets back exactly what it deposited.
(iv) `nonneg_*`: every step keeps all balances nonnegative under its stated limits.
(v) `cycle_total`: over the whole period the total rises by exactly `r`.

Limits: one project, one escrow, a yes/no condition; the condition's truth comes from outside (see stage 532). -/
noncomputable section
open scoped BigOperators

namespace Lifecycle

variable {H : Type*} [Fintype H]

structure St (H : Type*) where
  h : H → ℝ
  e : H → ℝ
  f : ℝ
  x : ℝ

def total (s : St H) : ℝ := ∑ i, s.h i + ∑ i, s.e i + s.f + s.x

def Ok (s : St H) : Prop := (∀ i, 0 ≤ s.h i) ∧ (∀ i, 0 ≤ s.e i) ∧ 0 ≤ s.f ∧ 0 ≤ s.x

def deposit (d : H → ℝ) (s : St H) : St H :=
  { h := fun i => s.h i - d i, e := fun i => s.e i + d i, f := s.f, x := s.x }

def release (cond : Bool) (s : St H) : St H :=
  if cond then { h := s.h, e := fun _ => 0, f := s.f + ∑ i, s.e i, x := s.x }
  else { h := fun i => s.h i + s.e i, e := fun _ => 0, f := s.f, x := s.x }

def spend (q : ℝ) (s : St H) : St H := { h := s.h, e := s.e, f := s.f - q, x := s.x + q }

def settle (σ : H → ℝ) (r : ℝ) (s : St H) : St H :=
  { h := fun i => s.h i + σ i * (s.f + r), e := s.e, f := 0, x := s.x }

theorem deposit_conserves (d : H → ℝ) (s : St H) : total (deposit d s) = total s := by
  unfold total deposit
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring

theorem release_conserves (cond : Bool) (s : St H) : total (release cond s) = total s := by
  unfold total release
  cases cond <;> simp [Finset.sum_add_distrib]
  ring

theorem spend_conserves (q : ℝ) (s : St H) : total (spend q s) = total s := by
  unfold total spend; ring

theorem settle_total {σ : H → ℝ} (hσ : ∑ i, σ i = 1) (r : ℝ) (s : St H) :
    total (settle σ r s) = total s + r := by
  unfold total settle
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hσ]; ring

/-- (iii) A failed condition refunds each deposit exactly. -/
theorem refund_exact (d : H → ℝ) (s : St H) (he : ∀ i, s.e i = 0) (i : H) :
    (release false (deposit d s)).h i = s.h i := by
  simp [release, deposit, he]

omit [Fintype H] in
theorem nonneg_deposit {d : H → ℝ} {s : St H} (hs : Ok s) (hd : ∀ i, 0 ≤ d i)
    (hle : ∀ i, d i ≤ s.h i) : Ok (deposit d s) :=
  ⟨fun i => sub_nonneg.2 (hle i), fun i => add_nonneg (hs.2.1 i) (hd i), hs.2.2.1, hs.2.2.2⟩

theorem nonneg_release (cond : Bool) {s : St H} (hs : Ok s) : Ok (release cond s) := by
  cases cond
  · exact ⟨fun i => add_nonneg (hs.1 i) (hs.2.1 i), fun _ => le_rfl, hs.2.2.1, hs.2.2.2⟩
  · exact ⟨hs.1, fun _ => le_rfl,
      add_nonneg hs.2.2.1 (Finset.sum_nonneg fun i _ => hs.2.1 i), hs.2.2.2⟩

omit [Fintype H] in
theorem nonneg_spend {q : ℝ} {s : St H} (hs : Ok s) (hq : 0 ≤ q) (hqf : q ≤ s.f) :
    Ok (spend q s) :=
  ⟨hs.1, hs.2.1, sub_nonneg.2 hqf, add_nonneg hs.2.2.2 hq⟩

omit [Fintype H] in
theorem nonneg_settle {σ : H → ℝ} (hσ : ∀ i, 0 ≤ σ i) {r : ℝ} (hr : 0 ≤ r) {s : St H}
    (hs : Ok s) : Ok (settle σ r s) :=
  ⟨fun i => add_nonneg (hs.1 i) (mul_nonneg (hσ i) (add_nonneg hs.2.2.1 hr)), hs.2.1, le_rfl,
    hs.2.2.2⟩

/-- (v) Over the period the total rises by exactly the revenue. -/
theorem cycle_total {σ : H → ℝ} (hσ : ∑ i, σ i = 1) (d : H → ℝ) (cond : Bool) (q r : ℝ)
    (s : St H) : total (settle σ r (spend q (release cond (deposit d s)))) = total s + r := by
  rw [settle_total hσ, spend_conserves, release_conserves, deposit_conserves]

end Lifecycle

end

#print axioms Lifecycle.cycle_total
#print axioms Lifecycle.refund_exact
#print axioms Lifecycle.nonneg_release
#print axioms Lifecycle.nonneg_settle
