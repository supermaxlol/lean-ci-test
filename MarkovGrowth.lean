import ExpectedGrowth
import UncertainRun
import GrowingState

/-! Stage 449: serially correlated shocks (a Markov chain) in the stage-443 run.

Stage 445 assumed i.i.d. shocks. Here the shock follows a Markov chain on a finite state set:
`P s s'` is the probability of moving from state `s` to `s'` (`P ≥ 0`, rows sum to 1). Given
the current state `s`, a path over the next `T` dates is `p : Fin T → Sh`, with probability
`mprob P T s p = P s p₀ · P p₀ p₁ ⋯` (defined recursively).

(i) `mprob_total`: path probabilities sum to 1 (rows of `P` sum to 1).
(ii) `sum_weighted`: for any per-state factor `g`, the expected product `E[Π_t g(p_t)]` equals
     the backward recursion `V 0 s = 1`, `V (T+1) s = Σ_{s'} P s s' g(s') V T s'`.
(iii) `markov_expected_units`: expected units of every issue at `T` are
      `V_T(s) · N_0` with `g = 1 + rate`, on the stage-443 run (via 445 `units_formula`).
      With i.i.d. rows (`P s s' = π s'`) this reduces to 445's `(1 + r̄)^T N_0`.
(iv) `persistence_raises_growth`: correlation matters. Two states (rates 1 and 1/2), each
     with long-run probability 1/2. Over two dates, i.i.d. shocks give expected growth 49/16;
     persistent shocks (stay with probability 3/4, starting from the long-run law) give 99/32,
     which is larger. The i.i.d. formula is wrong under correlation.

The share-concentration bound of 445 (iv) holds path by path, so it holds under any probability
law, Markov included. Not proved: expected household welfare. -/
noncomputable section
open scoped BigOperators

namespace MarkovGrowth
open StochasticGrowth GrowingState CanonicalState ExpectedGrowth

variable {Sh : Type*} [Fintype Sh]

/-- Probability of a path over the next `T` dates, starting after state `s`. -/
def mprob (P : Sh → Sh → ℝ) : (T : ℕ) → Sh → (Fin T → Sh) → ℝ
  | 0, _, _ => 1
  | T + 1, s, p => P s (p 0) * mprob P T (p 0) (Fin.tail p)

/-- Backward recursion for the expected product of a per-state factor `g`. -/
def V (P : Sh → Sh → ℝ) (g : Sh → ℝ) : ℕ → Sh → ℝ
  | 0, _ => 1
  | T + 1, s => ∑ s', P s s' * g s' * V P g T s'

theorem sum_cons {T : ℕ} (f : (Fin (T + 1) → Sh) → ℝ) :
    ∑ p, f p = ∑ a, ∑ q : Fin T → Sh, f (Fin.cons a q) := by
  rw [← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ : Fin (T + 1) => Sh).sum_comp]
  rfl

/-- (ii) Expected product = backward recursion. -/
theorem sum_weighted (P : Sh → Sh → ℝ) (g : Sh → ℝ) :
    ∀ T s, ∑ p : Fin T → Sh, mprob P T s p * ∏ t, g (p t) = V P g T s
  | 0, s => by simp [mprob, V]
  | T + 1, s => by
    rw [sum_cons]
    simp only [V]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ih := sum_weighted P g T a
    simp only [mprob, Fin.cons_zero, Fin.tail_cons, Fin.prod_univ_succ, Fin.cons_succ]
    rw [← ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring

theorem V_one (P : Sh → Sh → ℝ) (hP : ∀ s, ∑ s', P s s' = 1) :
    ∀ T s, V P (fun _ => 1) T s = 1
  | 0, _ => rfl
  | T + 1, s => by simp only [V, mul_one, V_one P hP T, hP]

/-- (i) Path probabilities sum to 1. -/
theorem mprob_total (P : Sh → Sh → ℝ) (hP : ∀ s, ∑ s', P s s' = 1) (T : ℕ) (s : Sh) :
    ∑ p : Fin T → Sh, mprob P T s p = 1 := by
  have h := sum_weighted P (fun _ => 1) T s
  simp only [Finset.prod_const_one, mul_one] at h
  rw [h, V_one P hP]

/-- (iii) Expected units on the stage-443 run under Markov shocks. -/
theorem markov_expected_units {H J S : Type*} [Fintype H] [Fintype J] [Fintype S] [Nonempty H]
    [Inhabited Sh] (rate : Sh → ℝ) {g0 : ℝ} (hg0 : 0 < g0) (hr : ∀ s, g0 ≤ rate s)
    (X : Sh → Inputs H J S) (init : GState H J) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (P : Sh → Sh → ℝ) (T : ℕ) (s : Sh) (j : J) :
    ∑ p : Fin T → Sh, mprob P T s p *
        (StochasticGrowth.run rate hg0 hr X init lam hl0 hl1 (ext p) T).N j
      = V P (fun s => 1 + rate s) T s * init.N j := by
  rw [← sum_weighted, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [units_formula, ext_prod p (fun s => 1 + rate s)]
  ring

/-- With i.i.d. rows the recursion is `(1 + r̄)^T`. -/
theorem iid_reduces (π : Sh → ℝ) (hπ : ∑ s, π s = 1) (rate : Sh → ℝ) :
    ∀ T s, V (fun _ s' => π s') (fun s => 1 + rate s) T s = (1 + ∑ s, π s * rate s) ^ T
  | 0, _ => by simp [V]
  | T + 1, s => by
    have e : ∑ s', π s' * (1 + rate s') = 1 + ∑ s, π s * rate s := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, hπ]
    simp only [V, iid_reduces π hπ rate T]
    rw [← Finset.sum_mul, e, pow_succ, mul_comm]

/-! ### (iv) Persistence raises expected growth -/

def Pp (b b' : Bool) : ℝ := if b = b' then 3 / 4 else 1 / 4
def gr (b : Bool) : ℝ := if b then 2 else 3 / 2

theorem persistence_raises_growth :
    (1 / 2) * V Pp gr 2 true + (1 / 2) * V Pp gr 2 false = 99 / 32 ∧
      V (fun _ _ => (1 / 2 : ℝ)) gr 2 true = 49 / 16 ∧
      (49 / 16 : ℝ) < 99 / 32 := by
  refine ⟨?_, ?_, by norm_num⟩ <;>
    simp [V, Pp, gr] <;> norm_num


/-- Witness (Stage 449): `markov_expected_units` on the shared model with
the persistent two-state chain `Pp` (stay with probability `3 / 4`), rates
`1` and `1 / 2`, mixed rule `lam = 1 / 2`, horizon `2`, starting in the
good state: expected units are `V Pp (1 + rate) 2 true * 6 = 657 / 32`. -/
theorem stage449_witness_markov_expected_units :
    ∑ p : Fin 2 → Bool,
        mprob Pp 2 true p *
          (StochasticGrowth.run (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2)
            (by norm_num) (fun b : Bool => by cases b <;> norm_num)
            (fun _ : Bool => UncertainRun.stage427Inputs)
            GrowingState.stage439GState ((1 : ℝ) / 2) (by norm_num) (by norm_num)
            (ext p) 2).N () = 657 / 32 := by
  rw [markov_expected_units (g0 := (1 : ℝ) / 2) _ (by norm_num)
    (fun b : Bool => by cases b <;> norm_num) _ GrowingState.stage439GState
    ((1 : ℝ) / 2) (by norm_num) (by norm_num) Pp 2 true ()]
  simp [V, Pp, GrowingState.stage439GState]; norm_num

/-- NEGATIVE (Stage 449): dropping the named hypothesis `hP`
(every row of `P` sums to `1`) of `mprob_total` in the same two-state
model, with every transition probability `1 / 4`: the path probabilities
over horizon `1` sum to `1 / 2`, not `1`. -/
theorem stage449_negative_drop_row_sum :
    ¬ ∑ p : Fin 1 → Bool,
      mprob (fun (_ : Bool) (_ : Bool) => (1 : ℝ) / 4) 1 true p = 1 := by
  rw [sum_cons]
  norm_num [mprob]

end MarkovGrowth

#print axioms MarkovGrowth.sum_cons
#print axioms MarkovGrowth.sum_weighted
#print axioms MarkovGrowth.mprob_total
#print axioms MarkovGrowth.markov_expected_units
#print axioms MarkovGrowth.iid_reduces
#print axioms MarkovGrowth.persistence_raises_growth
#print axioms MarkovGrowth.stage449_witness_markov_expected_units
#print axioms MarkovGrowth.stage449_negative_drop_row_sum
