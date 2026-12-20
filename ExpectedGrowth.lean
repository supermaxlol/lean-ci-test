import StochasticGrowth
import UncertainRun
import GrowingState

/-! Stage 445: a probability law on shocks and expectations for the stage-443 run.

Shocks are i.i.d. over dates with law `π` on a finite set of states (`π ≥ 0`, `Σ π = 1`).
Over a horizon `T`, a path is `p : Fin T → Sh` with probability `Π_t π(p_t)`; it is extended
past `T` by a fixed state (irrelevant before `T`, by non-anticipation).

(i) `prob_total`: path probabilities sum to 1.
(ii) `units_formula`: on every path, units at `T` are `Π_{t<T} (1 + rate ω_t) · N_0`.
(iii) `expected_units`: expected units at `T` are `(1 + r̄)^T · N_0`, with
      `r̄ = Σ_s π_s rate_s` the mean reinvestment rate. Independence turns the expected
      product into a product of expectations.
(iv) `expected_share_bound`: with no secondary trade, the expected distance of a household's
     share from `1/n` is at most `ρ(g0, lam)^T` times the initial distance. For `lam < 1`,
     `ρ < 1` (stage 435), so expected concentration falls geometrically.
(v) `two_state_expected`: states good/bad with probability 1/2, rates 1 and 1/2: expected
    units grow by `7/4` per date.

Not proved: correlated shocks over time, and expectations of household welfare. -/
noncomputable section
open scoped BigOperators

namespace ExpectedGrowth
open StochasticGrowth GrowingState ShareConvergence CanonicalState

variable {H J S Sh : Type*} [Fintype H] [Fintype J] [Fintype S] [Nonempty H]
  [Fintype Sh] [Inhabited Sh]
  (rate : Sh → ℝ) {g0 : ℝ} (hg0 : 0 < g0) (hr : ∀ s, g0 ≤ rate s)
  (X : Sh → Inputs H J S) (init : GState H J) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)

/-- Extend a finite-horizon path to all dates. -/
def ext {T : ℕ} (p : Fin T → Sh) (t : ℕ) : Sh := if h : t < T then p ⟨t, h⟩ else default

def prob (π : Sh → ℝ) {T : ℕ} (p : Fin T → Sh) : ℝ := ∏ t, π (p t)

omit [Inhabited Sh] in
theorem prob_total (π : Sh → ℝ) (hπ : ∑ s, π s = 1) (T : ℕ) :
    ∑ p : Fin T → Sh, prob π p = 1 := by
  unfold prob
  rw [← Fintype.prod_sum (fun _ : Fin T => π)]
  simp [hπ]

omit [Fintype Sh] [Inhabited Sh] in
theorem units_formula (ω : ℕ → Sh) (j : J) :
    ∀ T, (StochasticGrowth.run rate hg0 hr X init lam hl0 hl1 ω T).N j
      = (∏ t ∈ Finset.range T, (1 + rate (ω t))) * init.N j
  | 0 => by simp [StochasticGrowth.run, grow]
  | T + 1 => by
    rw [stoch_units, units_formula ω j T, Finset.prod_range_succ]
    ring

omit [Fintype Sh] in
theorem ext_prod {T : ℕ} (p : Fin T → Sh) (f : Sh → ℝ) :
    ∏ t ∈ Finset.range T, f (ext p t) = ∏ t : Fin T, f (p t) := by
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp [ext, t.isLt]

/-- (iii) Expected units grow at the mean reinvestment rate. -/
theorem expected_units (π : Sh → ℝ) (hπ : ∑ s, π s = 1) (T : ℕ) (j : J) :
    ∑ p : Fin T → Sh, prob π p * (StochasticGrowth.run rate hg0 hr X init lam hl0 hl1 (ext p) T).N j
      = (1 + ∑ s, π s * rate s) ^ T * init.N j := by
  have e : ∀ p : Fin T → Sh, prob π p * (StochasticGrowth.run rate hg0 hr X init lam hl0 hl1 (ext p) T).N j
      = (∏ t, π (p t) * (1 + rate (p t))) * init.N j := fun p => by
    rw [units_formula, ext_prod (f := fun s => 1 + rate s), prob, Finset.prod_mul_distrib]
    ring
  simp only [e]
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun _ : Fin T => fun s => π s * (1 + rate s))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 2
  simp only [mul_add, mul_one, Finset.sum_add_distrib, hπ]

/-- (iv) Expected distance from equal shares falls geometrically (no secondary trade). -/
theorem expected_share_bound (π : Sh → ℝ) (hπ0 : ∀ s, 0 ≤ π s) (hπ : ∑ s, π s = 1)
    (T : ℕ) (j : J) (i : H)
    (hnt : ∀ p : Fin T → Sh, NoTrade rate hg0 hr X init lam hl0 hl1 (ext p)) :
    ∑ p : Fin T → Sh, prob π p *
        |sh (StochasticGrowth.run rate hg0 hr X init lam hl0 hl1 (ext p) T) j i - 1 / Fintype.card H|
      ≤ rho g0 lam ^ T * |sh init j i - 1 / Fintype.card H| := by
  have hn : (Fintype.card H : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
  have hb : ∀ p : Fin T → Sh,
      |sh (StochasticGrowth.run rate hg0 hr X init lam hl0 hl1 (ext p) T) j i - 1 / Fintype.card H|
        ≤ rho g0 lam ^ T * |sh init j i - 1 / Fintype.card H| := fun p => by
    rw [StochasticGrowth.run, grow_path _ _ lam hl0 hl1 _ init j i (hnt p) T]
    exact path_dev_bound _ hg0 (fun t => hr (ext p t)) hl0 hl1 hn T
  calc ∑ p : Fin T → Sh, prob π p *
        |sh (StochasticGrowth.run rate hg0 hr X init lam hl0 hl1 (ext p) T) j i - 1 / Fintype.card H|
      ≤ ∑ p : Fin T → Sh, prob π p * (rho g0 lam ^ T * |sh init j i - 1 / Fintype.card H|) :=
        Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left (hb p) (Finset.prod_nonneg fun t _ => hπ0 _)
    _ = rho g0 lam ^ T * |sh init j i - 1 / Fintype.card H| := by
        rw [← Finset.sum_mul, prob_total π hπ, one_mul]

omit [Fintype H] [Fintype J] [Fintype S] [Nonempty H] [Fintype Sh] [Inhabited Sh] in
/-- (v) Two equally likely states with rates 1 and 1/2: expected growth factor 7/4. -/
theorem two_state_expected :
    1 + ∑ b : Bool, (1 / 2 : ℝ) * (if b then 1 else 1 / 2) = 7 / 4 := by
  simp; norm_num


/-- Witness (Stage 445): `expected_units` on the shared model with
two equally likely states, rates `1` and `1 / 2`, mixed rule
`lam = 1 / 2`, horizon `2`: expected units are `(7 / 4) ^ 2 * 6 = 147 / 8`. -/
theorem stage445_witness_expected_units :
    ∑ p : Fin 2 → Bool,
        prob (fun _ : Bool => (1 : ℝ) / 2) p *
          (StochasticGrowth.run (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2)
            (by norm_num) (fun b : Bool => by cases b <;> norm_num)
            (fun _ : Bool => UncertainRun.stage427Inputs)
            GrowingState.stage439GState ((1 : ℝ) / 2) (by norm_num) (by norm_num)
            (ext p) 2).N () = 147 / 8 := by
  rw [expected_units (g0 := (1 : ℝ) / 2) _ (by norm_num) (fun b : Bool => by cases b <;> norm_num) _
    GrowingState.stage439GState ((1 : ℝ) / 2) (by norm_num) (by norm_num)
    (fun _ : Bool => (1 : ℝ) / 2) (by simp; norm_num) 2 ()]
  simp [GrowingState.stage439GState]; norm_num

/-- NEGATIVE (Stage 445): dropping the named hypothesis `hπ`
(`∑ s, π s = 1`) of `prob_total` in the same two-state model, with
`π = 1` on both states: the path probabilities over horizon `2` sum to
`4`, not `1`. -/
theorem stage445_negative_drop_prob_total :
    ¬ ∑ p : Fin 2 → Bool, prob (fun _ : Bool => (1 : ℝ)) p = 1 := by
  norm_num [prob]

end ExpectedGrowth

#print axioms ExpectedGrowth.prob_total
#print axioms ExpectedGrowth.units_formula
#print axioms ExpectedGrowth.expected_units
#print axioms ExpectedGrowth.expected_share_bound
#print axioms ExpectedGrowth.two_state_expected
#print axioms ExpectedGrowth.stage445_witness_expected_units
#print axioms ExpectedGrowth.stage445_negative_drop_prob_total
