import Mathlib

/-!
Stage 301: costly state verification and interest-free debt.

A borrower needs `I` from a lender.  Project output `y s ≥ 0` depends on a finite state `s`
seen only by the borrower; the lender can verify the state at cost `c ≥ 0`.  A contract is a
payment `r s` as a function of the reported state and a set `V` of reports that trigger
verification (a lie found by verification is punished).  The lender's outside option is cash,
so it needs expected net receipts of at least `I`: there is no time premium.

Results.
* Truth-telling forces a debt shape: the payment is the same `D` on every unverified state,
  never above `D`, and every state with output below `D` must be verified.
* Townsend / Gale–Hellwig: standard debt `min (y, D)`, verified exactly on default, pays the
  lender at least as much in every state and verifies on a subset, so it dominates every
  truth-telling contract, including profit sharing with an audit in every state.
* Interest-free cap `r ≤ I`: the lender breaks even only if `r = I` and `y ≥ I` in every
  state with positive probability and verification costs nothing in expectation.  So any risk
  of default forces the face above the principal: under costly verification the markup is a
  default-and-verification premium, not a price of time.
* Collateral `K` is an exact substitute: interest-free debt at face `I` with collateral breaks
  even with no verification if and only if `y + K ≥ I` on the support.
-/

noncomputable section

open Finset

namespace CostlyVerification

variable {S : Type*}

/-- Truth-telling: in state `s`, reporting an unverified state `s'` whose payment is affordable
is never strictly better than the truth. -/
def IC (y r : S → ℝ) (V : Finset S) : Prop :=
  ∀ s s', s' ∉ V → r s' ≤ y s → r s ≤ r s'

/-- Limited liability: payments are non-negative and at most output. -/
def LL (y r : S → ℝ) : Prop := ∀ s, 0 ≤ r s ∧ r s ≤ y s

/-- Standard debt with face `D`. -/
def dpay (y : S → ℝ) (D : ℝ) (s : S) : ℝ := min (y s) D

theorem ic_cap (y r : S → ℝ) (V : Finset S) (hIC : IC y r V) (hLL : LL y r) (s s' : S)
    (hs' : s' ∉ V) : r s ≤ r s' := by
  by_contra h
  have h' : r s' < r s := lt_of_not_ge h
  exact h (hIC s s' hs' (le_trans h'.le (hLL s).2))

/-- **Truth-telling forces the debt shape.** -/
theorem ic_debt_form (y r : S → ℝ) (V : Finset S) (hIC : IC y r V) (hLL : LL y r) (s0 : S)
    (hs0 : s0 ∉ V) :
    (∀ s, r s ≤ r s0) ∧ (∀ s, s ∉ V → r s = r s0) ∧ (∀ s, y s < r s0 → s ∈ V) := by
  refine ⟨fun s => ic_cap y r V hIC hLL s s0 hs0,
    fun s hs => le_antisymm (ic_cap y r V hIC hLL s s0 hs0) (ic_cap y r V hIC hLL s0 s hs),
    fun s hy => ?_⟩
  by_contra hs
  have e : r s = r s0 :=
    le_antisymm (ic_cap y r V hIC hLL s s0 hs0) (ic_cap y r V hIC hLL s0 s hs)
  have := (hLL s).2
  linarith

theorem debt_ll (y : S → ℝ) (D : ℝ) (hy : ∀ s, 0 ≤ y s) (hD : 0 ≤ D) : LL y (dpay y D) :=
  fun s => ⟨le_min (hy s) hD, min_le_left _ _⟩

variable [Fintype S]

/-- Default set of standard debt: verify exactly when output is below the face. -/
def dver (y : S → ℝ) (D : ℝ) : Finset S := univ.filter fun s => y s < D

/-- Lender's expected receipts net of expected verification cost. -/
def lnet (π : S → ℝ) (c : ℝ) (r : S → ℝ) (V : Finset S) : ℝ :=
  ∑ s, π s * r s - c * ∑ s ∈ V, π s

theorem debt_ic (y : S → ℝ) (D : ℝ) : IC y (dpay y D) (dver y D) := by
  intro s s' hs' _
  have hD : D ≤ y s' := by
    by_contra h
    exact hs' (mem_filter.2 ⟨mem_univ _, lt_of_not_ge h⟩)
  have e : dpay y D s' = D := min_eq_right hD
  rw [e]
  exact min_le_right (y s) D

theorem debt_dominates (y r : S → ℝ) (V : Finset S) (D : ℝ) (hLL : LL y r)
    (hcap : ∀ s, r s ≤ D) (hver : ∀ s, y s < D → s ∈ V) :
    (∀ s, r s ≤ dpay y D s) ∧ dver y D ⊆ V :=
  ⟨fun s => le_min (hLL s).2 (hcap s), fun s hs => hver s (mem_filter.1 hs).2⟩

theorem lnet_mono (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s) (c : ℝ) (hc : 0 ≤ c) (r r' : S → ℝ)
    (V V' : Finset S) (hr : ∀ s, r s ≤ r' s) (hV : V' ⊆ V) :
    lnet π c r V ≤ lnet π c r' V' := by
  unfold lnet
  have h1 : ∑ s, π s * r s ≤ ∑ s, π s * r' s :=
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hr s) (hπ s)
  have h2 : ∑ s ∈ V', π s ≤ ∑ s ∈ V, π s :=
    Finset.sum_le_sum_of_subset_of_nonneg hV fun s _ _ => hπ s
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  linarith

/-- **Townsend / Gale–Hellwig on a finite state space.**  Every truth-telling contract with
some unverified state is dominated by standard debt with the same face. -/
theorem townsend (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s) (c : ℝ) (hc : 0 ≤ c) (y r : S → ℝ)
    (V : Finset S) (hy : ∀ s, 0 ≤ y s) (hIC : IC y r V) (hLL : LL y r) (s0 : S)
    (hs0 : s0 ∉ V) :
    IC y (dpay y (r s0)) (dver y (r s0)) ∧ LL y (dpay y (r s0)) ∧
      (∀ s, r s ≤ dpay y (r s0) s) ∧ dver y (r s0) ⊆ V ∧
      lnet π c r V ≤ lnet π c (dpay y (r s0)) (dver y (r s0)) ∧
      ∑ s ∈ dver y (r s0), π s ≤ ∑ s ∈ V, π s := by
  obtain ⟨h1, -, h3⟩ := ic_debt_form y r V hIC hLL s0 hs0
  obtain ⟨d1, d2⟩ := debt_dominates y r V (r s0) hLL h1 h3
  exact ⟨debt_ic _ _, debt_ll y _ hy (hLL s0).1, d1, d2, lnet_mono π hπ c hc _ _ _ _ d1 d2,
    Finset.sum_le_sum_of_subset_of_nonneg d2 fun s _ _ => hπ s⟩

/-- Profit sharing with an audit in every state is dominated by debt with any face that
bounds its payments. -/
theorem full_audit_dominated (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s) (c : ℝ) (hc : 0 ≤ c)
    (y r : S → ℝ) (hLL : LL y r) (D : ℝ) (hcap : ∀ s, r s ≤ D) :
    (∀ s, r s ≤ dpay y D s) ∧ lnet π c r univ ≤ lnet π c (dpay y D) (dver y D) := by
  obtain ⟨d1, d2⟩ := debt_dominates y r univ D hLL hcap (fun s _ => mem_univ s)
  exact ⟨d1, lnet_mono π hπ c hc _ _ _ _ d1 d2⟩

/-- **Interest-free cap.**  If no payment exceeds the principal, the lender gets at most `I`,
and breaks even only when every positive-probability state pays exactly `I` (so output is at
least `I` there) and expected verification cost is zero. -/
theorem interest_free_bound (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) (c : ℝ)
    (hc : 0 ≤ c) (I : ℝ) (y r : S → ℝ) (V : Finset S) (hLL : LL y r) (hcap : ∀ s, r s ≤ I) :
    lnet π c r V ≤ I ∧ (I ≤ lnet π c r V →
      (∀ s, 0 < π s → r s = I ∧ I ≤ y s) ∧ c * ∑ s ∈ V, π s = 0) := by
  have hPV : 0 ≤ ∑ s ∈ V, π s := Finset.sum_nonneg fun s _ => hπ s
  have hcP := mul_nonneg hc hPV
  have hgap : ∑ s, π s * (I - r s) = I - ∑ s, π s * r s := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ1, one_mul]
  have hnn : ∀ s, 0 ≤ π s * (I - r s) := fun s => mul_nonneg (hπ s) (by linarith [hcap s])
  have hsum : 0 ≤ ∑ s, π s * (I - r s) := Finset.sum_nonneg fun s _ => hnn s
  unfold lnet
  refine ⟨by linarith, fun hge => ?_⟩
  have hz : ∑ s, π s * (I - r s) = 0 := le_antisymm (by linarith) hsum
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hnn s).1 hz
  refine ⟨fun s hs => ?_, by linarith⟩
  have h0 := hz' s (mem_univ s)
  have hr : r s = I := by
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · linarith
  refine ⟨hr, ?_⟩
  rw [← hr]
  exact (hLL s).2

/-- **With default risk the face must exceed the principal.** -/
theorem markup_needed (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) (c : ℝ)
    (hc : 0 ≤ c) (y : S → ℝ) (I D : ℝ) (hy0 : ∀ s, 0 ≤ y s) (hD : 0 ≤ D)
    (hrisk : ∃ s, 0 < π s ∧ y s < I) (hbreak : I ≤ lnet π c (dpay y D) (dver y D)) : I < D := by
  by_contra h
  have hDI : D ≤ I := not_lt.1 h
  obtain ⟨s, hs, hys⟩ := hrisk
  have key := ((interest_free_bound π hπ hπ1 c hc I y (dpay y D) (dver y D)
    (debt_ll y D hy0 hD) (fun s => le_trans (min_le_right (y s) D) hDI)).2 hbreak).1 s hs
  have h2 : dpay y D s ≤ y s := min_le_left _ _
  linarith [key.1]

/-- **Riskless projects need no markup and no verification.** -/
theorem riskless_qard (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) (c : ℝ)
    (y : S → ℝ) (I : ℝ) (hsafe : ∀ s, 0 < π s → I ≤ y s) :
    lnet π c (dpay y I) (dver y I) = I := by
  unfold lnet
  have h1 : ∑ s, π s * dpay y I s = ∑ s, π s * I := Finset.sum_congr rfl fun s _ => by
    rcases (hπ s).lt_or_eq with h | h
    · rw [show dpay y I s = I from min_eq_right (hsafe s h)]
    · rw [← h]; ring
  have h2 : ∑ s ∈ dver y I, π s = 0 := Finset.sum_eq_zero fun s hs => by
    have hlt : y s < I := (mem_filter.1 hs).2
    rcases (hπ s).lt_or_eq with h | h
    · exact absurd hlt (not_lt.2 (hsafe s h))
    · exact h.symm
  rw [h1, h2, ← Finset.sum_mul, hπ1]
  ring

/-- **Collateral makes interest-free debt work.**  With collateral `K` covering the principal
on the support, debt at face `I` is truth-telling, never pays above `I`, and breaks even. -/
theorem collateral_qard (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) (c : ℝ)
    (y : S → ℝ) (K I : ℝ) (hy : ∀ s, 0 ≤ y s) (hK : 0 ≤ K) (hI : 0 ≤ I)
    (hcov : ∀ s, 0 < π s → I ≤ y s + K) :
    IC (fun s => y s + K) (dpay (fun s => y s + K) I) (dver (fun s => y s + K) I) ∧
      LL (fun s => y s + K) (dpay (fun s => y s + K) I) ∧
      (∀ s, dpay (fun s => y s + K) I s ≤ I) ∧
      lnet π c (dpay (fun s => y s + K) I) (dver (fun s => y s + K) I) = I :=
  ⟨debt_ic _ _, debt_ll _ _ (fun s => add_nonneg (hy s) hK) hI, fun _ => min_le_right _ _,
    riskless_qard π hπ hπ1 c _ I hcov⟩

/-- **And collateral coverage is necessary** for any interest-free contract to break even. -/
theorem collateral_necessary (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) (c : ℝ)
    (hc : 0 ≤ c) (y r : S → ℝ) (K I : ℝ) (V : Finset S) (hLL : LL (fun s => y s + K) r)
    (hcap : ∀ s, r s ≤ I) (hge : I ≤ lnet π c r V) : ∀ s, 0 < π s → I ≤ y s + K :=
  fun s hs => (((interest_free_bound π hπ hπ1 c hc I _ r V hLL hcap).2 hge).1 s hs).2

/-- Non-vacuity witness for `townsend`: two equally likely states,
output `![1, 4]`, verification cost `1`, and the truth-telling contract
paying `![1, 2]` with verification only in the low state `0`, leaving
state `1` unverified. Every hypothesis holds and the headline is
applied; the dominating debt has face `2`, verified exactly on
default. -/
theorem townsend_witness :
    (∀ s, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) s) ∧ (0 ≤ (1 : ℝ)) ∧
    (∀ s, 0 ≤ (![1, 4] : Fin 2 → ℝ) s) ∧
    IC (![1, 4] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℝ) {0} ∧
    LL (![1, 4] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℝ) ∧
    (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) ∧
    (IC (![1, 4] : Fin 2 → ℝ) (dpay (![1, 4] : Fin 2 → ℝ)
        ((![1, 2] : Fin 2 → ℝ) 1))
      (dver (![1, 4] : Fin 2 → ℝ) ((![1, 2] : Fin 2 → ℝ) 1)) ∧
    LL (![1, 4] : Fin 2 → ℝ) (dpay (![1, 4] : Fin 2 → ℝ)
        ((![1, 2] : Fin 2 → ℝ) 1)) ∧
    (∀ s, (![1, 2] : Fin 2 → ℝ) s ≤
      dpay (![1, 4] : Fin 2 → ℝ) ((![1, 2] : Fin 2 → ℝ) 1) s) ∧
    dver (![1, 4] : Fin 2 → ℝ) ((![1, 2] : Fin 2 → ℝ) 1) ⊆ {0} ∧
    lnet (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 (![1, 2] : Fin 2 → ℝ) {0} ≤
      lnet (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1
        (dpay (![1, 4] : Fin 2 → ℝ) ((![1, 2] : Fin 2 → ℝ) 1))
        (dver (![1, 4] : Fin 2 → ℝ) ((![1, 2] : Fin 2 → ℝ) 1)) ∧
    ∑ s ∈ dver (![1, 4] : Fin 2 → ℝ) ((![1, 2] : Fin 2 → ℝ) 1),
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) s ≤
      ∑ s ∈ ({0} : Finset (Fin 2)), (![1 / 2, 1 / 2] : Fin 2 → ℝ) s) := by
  have hπ : ∀ s, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) s := by
    intro s
    fin_cases s <;> norm_num
  have hy : ∀ s, 0 ≤ (![1, 4] : Fin 2 → ℝ) s := by
    intro s
    fin_cases s <;> norm_num
  have hIC : IC (![1, 4] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℝ) {0} := by
    intro s s' hs' h
    fin_cases s <;> fin_cases s' <;> simp at hs' <;> norm_num at h ⊢
  have hLL : LL (![1, 4] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℝ) := by
    intro s
    fin_cases s <;> constructor <;> norm_num
  have hs0 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  exact ⟨hπ, by norm_num, hy, hIC, hLL, hs0,
    townsend (![1 / 2, 1 / 2]) hπ 1 (by norm_num) ![1, 4] ![1, 2] {0}
      hy hIC hLL 1 hs0⟩

/-- NEGATIVE for `townsend`, dropping the named truth-telling
hypothesis `hIC`. Same probabilities, cost, output, verification set
and unverified state, but the contract pays `![1, 1 / 2]`: in state `0`
the borrower gains by reporting state `1`, so truth-telling fails, and
the conclusion fails with it, since the payment `1` in state `0`
exceeds the dominating debt payment `min 1 (1 / 2) = 1 / 2` at face
`r 1 = 1 / 2`. Every other hypothesis still holds. -/
theorem townsend_NEGATIVE :
    (∀ s, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) s) ∧ (0 ≤ (1 : ℝ)) ∧
    (∀ s, 0 ≤ (![1, 4] : Fin 2 → ℝ) s) ∧
    ¬ IC (![1, 4] : Fin 2 → ℝ) (![1, 1 / 2] : Fin 2 → ℝ) {0} ∧
    LL (![1, 4] : Fin 2 → ℝ) (![1, 1 / 2] : Fin 2 → ℝ) ∧
    (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) ∧
    ¬ (IC (![1, 4] : Fin 2 → ℝ) (dpay (![1, 4] : Fin 2 → ℝ)
          ((![1, 1 / 2] : Fin 2 → ℝ) 1))
        (dver (![1, 4] : Fin 2 → ℝ) ((![1, 1 / 2] : Fin 2 → ℝ) 1)) ∧
      LL (![1, 4] : Fin 2 → ℝ) (dpay (![1, 4] : Fin 2 → ℝ)
          ((![1, 1 / 2] : Fin 2 → ℝ) 1)) ∧
      (∀ s, (![1, 1 / 2] : Fin 2 → ℝ) s ≤
        dpay (![1, 4] : Fin 2 → ℝ) ((![1, 1 / 2] : Fin 2 → ℝ) 1) s) ∧
      dver (![1, 4] : Fin 2 → ℝ) ((![1, 1 / 2] : Fin 2 → ℝ) 1) ⊆ {0} ∧
      lnet (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 (![1, 1 / 2] : Fin 2 → ℝ) {0} ≤
        lnet (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1
          (dpay (![1, 4] : Fin 2 → ℝ) ((![1, 1 / 2] : Fin 2 → ℝ) 1))
          (dver (![1, 4] : Fin 2 → ℝ) ((![1, 1 / 2] : Fin 2 → ℝ) 1)) ∧
      ∑ s ∈ dver (![1, 4] : Fin 2 → ℝ) ((![1, 1 / 2] : Fin 2 → ℝ) 1),
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) s ≤
        ∑ s ∈ ({0} : Finset (Fin 2)), (![1 / 2, 1 / 2] : Fin 2 → ℝ) s) := by
  have hπ : ∀ s, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) s := by
    intro s
    fin_cases s <;> norm_num
  have hy : ∀ s, 0 ≤ (![1, 4] : Fin 2 → ℝ) s := by
    intro s
    fin_cases s <;> norm_num
  have hLL : LL (![1, 4] : Fin 2 → ℝ) (![1, 1 / 2] : Fin 2 → ℝ) := by
    intro s
    fin_cases s <;> constructor <;> norm_num
  have hs0 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  refine ⟨hπ, by norm_num, hy, ?_, hLL, hs0, ?_⟩
  · intro h
    have hle := h 0 1 hs0 (by norm_num)
    norm_num at hle
  · intro h
    have hle := h.2.2.1 0
    simp only [dpay] at hle
    norm_num at hle

end CostlyVerification

end

#print axioms CostlyVerification.ic_debt_form
#print axioms CostlyVerification.debt_ic
#print axioms CostlyVerification.debt_dominates
#print axioms CostlyVerification.lnet_mono
#print axioms CostlyVerification.townsend
#print axioms CostlyVerification.full_audit_dominated
#print axioms CostlyVerification.interest_free_bound
#print axioms CostlyVerification.markup_needed
#print axioms CostlyVerification.riskless_qard
#print axioms CostlyVerification.collateral_qard
#print axioms CostlyVerification.collateral_necessary
#print axioms CostlyVerification.townsend_witness
#print axioms CostlyVerification.townsend_NEGATIVE
