import ReserveChoice
import ConstitutionEquilibrium

/-! Stage 835: the constitution when primitives change over time, and the transition between steady states.

829 fixes one claims bound `Lmax`. Here the bound `Lb t` and the inflow `I t` may change from date to date, and the
capacity `C t` is chosen date by date. `coversTV Lb C T` says every claims path with `0 ≤ L t ≤ Lb t` is paid in full
at every date, drawing on the reserve `T` for the excess `L t − C t` as in 826.

(i)   `coversTV_of_le`: capacity at least the bound at every date covers with any reserve; the reserve is never drawn.
(ii)  `covers_of_gap_sum`: more generally, if the total gap `Σ_{s ≤ t} max (Lb s − C s) 0` stays within `T` at every
      date, the constitution covers. The reserve pays for capacity that lags behind the bound.
(iii) `persistent_gap_fails`: if after some date the capacity stays at least `a > 0` below the bound, no finite
      reserve covers. So in the long run capacity must follow the bound date by date.
(iv)  `phase_in`: the transition from a steady state with bound `L0` to one with a higher bound `L1`, the change
      taking effect at date `t0`. Keeping the old capacity `L0` for `k` more dates covers exactly when
      `k (L1 − L0) ≤ T`. So the reserve buys a phase-in of at most `T / (L1 − L0)` dates, during which members keep
      the higher payout `I − L0`; with `k = 0` the switch is immediate and needs no reserve.
(v)   `constitution_tv`: at every date the closed-form constitution of 806 with capacity `C t < I t` has claims cap
      `C t` and pays members `I t − C t`.

Not claimed: a welfare comparison of phase-in lengths (it depends on the members' discounting, a primitive); paths of
the energy capacity between steady states (812 covers own-funded capacity under a depreciation bound). -/
noncomputable section
open scoped BigOperators
open Finset

namespace ConstitutionTransition
open RepeatedShocks SustainablePayout ClaimsIncentive ConstitutionEquilibrium

/-- Every claims path within the time-varying bound is paid in full at every date. -/
def coversTV (Lb C : ℕ → ℝ) (T : ℝ) : Prop :=
  ∀ L : ℕ → ℝ, (∀ t, 0 ≤ L t ∧ L t ≤ Lb t) → ∀ t, max (L t - C t) 0 ≤ T - d (fun s => L s - C s) t

/-- The shortfall never exceeds the sum of past positive excesses. -/
theorem d_le_sum (x : ℕ → ℝ) : ∀ t, d x t ≤ ∑ s ∈ range t, max (x s) 0 := by
  intro t
  induction t with
  | zero => simp [d]
  | succ t ih =>
    show max 0 (d x t + x t) ≤ _
    rw [sum_range_succ]
    apply max_le
    · exact add_nonneg (sum_nonneg (fun s _ => le_max_right _ _)) (le_max_right _ _)
    · linarith [le_max_left (x t) 0]

/-- The shortfall grows by at least `a` on each date with excess at least `a`. -/
theorem d_ge (x : ℕ → ℝ) {a : ℝ} {t0 : ℕ} : ∀ j : ℕ, (∀ s, t0 ≤ s → s < t0 + j → a ≤ x s) →
    j * a ≤ d x (t0 + j) := by
  intro j
  induction j with
  | zero => intro _; simpa using d_nonneg x t0
  | succ j ih =>
    intro h
    have h1 := ih (fun s hs hs' => h s hs (by omega))
    have h2 := h (t0 + j) (by omega) (by omega)
    show _ ≤ max 0 (d x (t0 + j) + x (t0 + j))
    push_cast
    linarith [le_max_right 0 (d x (t0 + j) + x (t0 + j))]

/-- (ii) A gap whose running total stays within the reserve is covered. -/
theorem covers_of_gap_sum {Lb C : ℕ → ℝ} {T : ℝ}
    (hsum : ∀ t, ∑ s ∈ range (t + 1), max (Lb s - C s) 0 ≤ T) : coversTV Lb C T := by
  intro L hL t
  have hx : ∀ s, max (L s - C s) 0 ≤ max (Lb s - C s) 0 := fun s =>
    max_le_max (by linarith [(hL s).2]) le_rfl
  have h1 := d_le_sum (fun s => L s - C s) t
  have h2 : ∑ s ∈ range t, max (L s - C s) 0 ≤ ∑ s ∈ range t, max (Lb s - C s) 0 :=
    sum_le_sum (fun s _ => hx s)
  have h3 := hsum t
  rw [sum_range_succ] at h3
  linarith [hx t]

/-- (i) Capacity at least the bound covers with any reserve. -/
theorem coversTV_of_le {Lb C : ℕ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hC : ∀ t, Lb t ≤ C t) : coversTV Lb C T :=
  covers_of_gap_sum (fun t => by
    rw [sum_eq_zero (fun s _ => max_eq_right (by linarith [hC s]))]; exact hT)

/-- (iii) A persistent gap cannot be covered by any reserve. -/
theorem persistent_gap_fails {Lb C : ℕ → ℝ} {T a : ℝ} {t0 : ℕ} (hLb : ∀ t, 0 ≤ Lb t) (ha : 0 < a)
    (hgap : ∀ t, t0 ≤ t → C t + a ≤ Lb t) : ¬ coversTV Lb C T := by
  intro hc
  obtain ⟨j, hj⟩ := exists_nat_gt (T / a)
  have hcov := hc Lb (fun t => ⟨hLb t, le_rfl⟩) (t0 + j)
  have hd := d_ge (fun s => Lb s - C s) (a := a) (t0 := t0) j
    (fun s hs _ => by linarith [hgap s hs])
  have hx : a ≤ max (Lb (t0 + j) - C (t0 + j)) 0 := le_max_of_le_left (by linarith [hgap (t0 + j) (by omega)])
  have : T < j * a := (div_lt_iff₀ ha).1 hj
  linarith

/-- The bound switches from `L0` to `L1` at `t0`. -/
def Lb (t0 : ℕ) (L0 L1 : ℝ) (t : ℕ) : ℝ := if t < t0 then L0 else L1

/-- The old capacity is kept for `k` dates after the switch. -/
def Cp (t0 k : ℕ) (L0 L1 : ℝ) (t : ℕ) : ℝ := if t < t0 + k then L0 else L1

/-- (iv) A phase-in of `k` dates covers exactly when `k (L1 − L0) ≤ T`. -/
theorem phase_in {L0 L1 T : ℝ} (t0 k : ℕ) (hL0 : 0 ≤ L0) (hL : L0 < L1) :
    coversTV (Lb t0 L0 L1) (Cp t0 k L0 L1) T ↔ k * (L1 - L0) ≤ T := by
  have gap : ∀ s, max (Lb t0 L0 L1 s - Cp t0 k L0 L1 s) 0 =
      if s ∈ Ico t0 (t0 + k) then L1 - L0 else 0 := by
    intro s
    unfold Lb Cp
    by_cases h1 : s < t0
    · have h2 : s < t0 + k := by omega
      have h3 : s ∉ Ico t0 (t0 + k) := by simp [mem_Ico]; omega
      simp [h1, h2, h3]
    · by_cases h2 : s < t0 + k
      · have h3 : s ∈ Ico t0 (t0 + k) := by simp [mem_Ico]; omega
        simp [h1, h2, h3]; linarith
      · have h3 : s ∉ Ico t0 (t0 + k) := by simp [mem_Ico]; omega
        simp [h1, h2, h3]
  constructor
  · intro hc
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have := hc (fun _ => 0) (fun t => ⟨le_rfl, by unfold Lb; split_ifs <;> linarith⟩) 0
      simp only [d] at this
      have h0 : max ((0 : ℝ) - Cp t0 0 L0 L1 0) 0 = 0 := max_eq_right (by unfold Cp; split_ifs <;> linarith)
      rw [h0] at this; simpa using this
    · have hcov := hc (Lb t0 L0 L1) (fun t => ⟨by unfold Lb; split_ifs <;> linarith, le_rfl⟩) (t0 + (k - 1))
      have hd := d_ge (fun s => Lb t0 L0 L1 s - Cp t0 k L0 L1 s) (a := L1 - L0) (t0 := t0) (k - 1)
        (fun s hs hs' => by
          have := gap s
          have hm : s ∈ Ico t0 (t0 + k) := by simp [mem_Ico]; omega
          simp only [hm, ↓reduceIte] at this
          unfold Lb Cp at this ⊢
          have hs1 : ¬ s < t0 := by omega
          have hs2 : s < t0 + k := by omega
          simp [hs1, hs2] at this ⊢)
      have hx := gap (t0 + (k - 1))
      have hm : t0 + (k - 1) ∈ Ico t0 (t0 + k) := by simp [mem_Ico]; omega
      simp only [hm, ↓reduceIte] at hx
      rw [hx] at hcov
      have e : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; simp
      rw [e] at hd
      nlinarith
  · intro hk
    apply covers_of_gap_sum
    intro t
    rw [sum_congr rfl (fun s _ => gap s), sum_ite_mem, sum_const, nsmul_eq_mul]
    have hcardN : (range (t + 1) ∩ Ico t0 (t0 + k)).card ≤ k :=
      (card_le_card inter_subset_right).trans (by simp)
    have hcard : ((range (t + 1) ∩ Ico t0 (t0 + k)).card : ℝ) ≤ k := by exact_mod_cast hcardN
    nlinarith

/-- (v) The date-`t` constitution has claims cap `C t` and pays members `I t − C t`. -/
theorem constitution_tv {I C : ℕ → ℝ} {T : ℝ} (hT : 0 < T) (hC : ∀ t, 0 < C t) (hCI : ∀ t, C t < I t) (t : ℕ) :
    capc (I t) (rh (I t) (C t) T) (kh (C t) T) = C t ∧
    pay (kh (C t) T) (I t) (rh (I t) (C t) T) = I t - C t := by
  have hc := capc_hat hT (hCI t) (hC t)
  have hk := kh_mem hT (hC t)
  have hr := rh_mem hT (hCI t) (hC t)
  have hp := pay_add_cap hk.1 hk.2 hr.1.le (I := I t)
  refine ⟨hc, ?_⟩
  rw [hc] at hp; linarith

#print axioms ConstitutionTransition.d_le_sum
#print axioms ConstitutionTransition.d_ge
#print axioms ConstitutionTransition.covers_of_gap_sum
#print axioms ConstitutionTransition.coversTV_of_le
#print axioms ConstitutionTransition.persistent_gap_fails
#print axioms ConstitutionTransition.phase_in
#print axioms ConstitutionTransition.constitution_tv

end ConstitutionTransition
