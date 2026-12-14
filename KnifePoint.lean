import KnifeReturn

/-! Stage 603 (draft): exact return of the knife-edge wealth ratio, settled in two cases.

Stage 594 shows that at the knife edge (mean-zero one-period log ratio `f`, independent identically distributed
periods) the log ratio `S_n = ∑_{i<n} f(ω_i)` almost surely swings to both sides without bound and returns to within
one period's move of its start infinitely often. It left exact return OPEN. Here:

(i)   `hits_zero`, `ae_point`: if every one-period move is an integer multiple of some `h > 0` and never falls by more
      than `h` (a skip-free lattice, e.g. the ratio is multiplied by `e^h` or `e^(−h)`, or by `e^(kh)` with `k ≥ −1`),
      then almost surely the ratio returns EXACTLY to its starting value infinitely often. Deterministic core: a
      path on the lattice that goes from positive to non-positive, falling at most one step at a time, hits zero.
(ii)  `no_return`: if no nonzero nonnegative integer combination of the one-period moves is zero (the moves are
      incommensurate), the ratio NEVER returns exactly to its start after date zero, on every path.
(iii) `sqrt_two_example`: such cases exist at the knife edge: moves `1` and `−√2` with probabilities
      `√2/(1+√2)` and `1/(1+√2)` have mean zero and no exact return.

So exact point recurrence is true for skip-free lattice moves and false for incommensurate moves; it is not a
property of the knife edge alone. Still OPEN: lattice moves that can fall by more than one step (one-dimensional
Pólya recurrence, not in Mathlib) and return to arbitrarily small windows in the incommensurate case
(Chung–Fuchs). Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory Finset

namespace KnifePoint
open KnifeWander (psum)

/-- On the lattice: every value is an integer multiple of `h`. -/
theorem lattice {S : ℕ → ℝ} {h : ℝ} (h0 : S 0 = 0) (hstep : ∀ i, ∃ k : ℤ, S (i + 1) - S i = k * h) :
    ∀ n, ∃ z : ℤ, S n = z * h := by
  intro n
  induction n with
  | zero => exact ⟨0, by simp [h0]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨k, hk⟩ := hstep n
    exact ⟨z + k, by push_cast; linarith⟩

/-- (i) Deterministic core: a skip-free lattice path crossing from positive to non-positive hits zero. -/
theorem hits_zero {S : ℕ → ℝ} {h : ℝ} (hh : 0 < h) (h0 : S 0 = 0)
    (hstep : ∀ i, ∃ k : ℤ, -1 ≤ k ∧ S (i + 1) - S i = k * h) {a : ℕ} (ha : 0 < S a) :
    ∀ b, a ≤ b → S b ≤ 0 → ∃ n, a < n ∧ n ≤ b ∧ S n = 0 := by
  have hlat := lattice h0 fun i => (hstep i).imp fun k hk => hk.2
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro hb; linarith
  | succ b hab ih =>
    intro hb1
    by_cases hSb : S b ≤ 0
    · obtain ⟨n, h1, h2, h3⟩ := ih hSb
      exact ⟨n, h1, by omega, h3⟩
    · push Not at hSb
      obtain ⟨z, hz⟩ := hlat b
      have hzpos : (0 : ℤ) < z := by
        by_contra hc
        push Not at hc
        have : (z : ℝ) ≤ 0 := by exact_mod_cast hc
        nlinarith
      have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (show (1 : ℤ) ≤ z by omega)
      obtain ⟨k, hk1, hk⟩ := hstep b
      have hk1' : (-1 : ℝ) ≤ k := by exact_mod_cast hk1
      have : 0 ≤ S (b + 1) := by nlinarith
      exact ⟨b + 1, by omega, le_refl _, le_antisymm hb1 this⟩

variable {Sx : Type*} [Fintype Sx] [MeasurableSpace Sx] [MeasurableSingletonClass Sx]
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- (i) Skip-free lattice moves: almost surely the ratio returns exactly to its start infinitely often. -/
theorem ae_point (f : Sx → ℝ) {ω : ℕ → Ω → Sx} (hm : ∀ i, Measurable (ω i))
    (hind : iIndepFun ω μ) (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ)
    (h0 : ∫ x, f (ω 0 x) ∂μ = 0) {s : Sx} (hfs : f s ≠ 0) (hps : 0 < μ (ω 0 ⁻¹' {s}))
    {h : ℝ} (hh : 0 < h) (hlat : ∀ t, ∃ k : ℤ, -1 ≤ k ∧ f t = k * h) :
    ∀ᵐ x ∂μ, ∀ m : ℕ, ∃ n, m ≤ n ∧ psum f ω n x = 0 := by
  filter_upwards [KnifeReturn.ae_unbdd f hm hind hid h0 hfs hps] with x hx
  obtain ⟨hA, hB⟩ := hx
  intro m
  obtain ⟨a, ham, ha⟩ := KnifeReturn.exceeds hA 0 m
  obtain ⟨b, hba, hb⟩ := KnifeReturn.below hB 0 a
  have hS0 : psum f ω 0 x = 0 := by simp [psum]
  have hstep : ∀ i, ∃ k : ℤ, -1 ≤ k ∧ psum f ω (i + 1) x - psum f ω i x = k * h := fun i => by
    simp only [psum, sum_range_succ, add_sub_cancel_left]
    exact hlat _
  obtain ⟨n, han, -, hn⟩ := hits_zero (S := fun n => psum f ω n x) hh hS0 hstep ha b hba hb.le
  exact ⟨n, by omega, hn⟩

omit [MeasurableSpace Sx] [MeasurableSingletonClass Sx] in
/-- (ii) Incommensurate moves: no exact return after date zero, on any path. -/
theorem no_return {f : Sx → ℝ} (hinc : ∀ N : Sx → ℕ, ∑ t, (N t : ℝ) * f t = 0 → ∀ t, N t = 0)
    (ω : ℕ → Sx) {n : ℕ} (hn : 0 < n) : ∑ i ∈ range n, f (ω i) ≠ 0 := by
  classical
  intro h
  set N : Sx → ℕ := fun t => ((range n).filter fun i => ω i = t).card with hN
  have hcount : ∑ i ∈ range n, f (ω i) = ∑ t, (N t : ℝ) * f t := by
    rw [← sum_fiberwise (range n) ω fun i => f (ω i)]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2], sum_const, nsmul_eq_mul]
  have hall := hinc N (hcount ▸ h)
  have htot : ∑ t, N t = n := by
    have := sum_fiberwise (range n) ω fun _ => (1 : ℕ)
    simp only [sum_const, smul_eq_mul, mul_one, card_range] at this
    exact this
  have : ∑ t, N t = 0 := sum_eq_zero fun t _ => hall t
  omega

/-- (iii) Moves `1` and `−√2`: mean zero under probabilities `√2/(1+√2)`, `1/(1+√2)`. -/
theorem sqrt_two_mean :
    Real.sqrt 2 / (1 + Real.sqrt 2) * 1 + 1 / (1 + Real.sqrt 2) * (-Real.sqrt 2) = 0 := by
  have : 0 < 1 + Real.sqrt 2 := by positivity
  field_simp
  ring

/-- (iii) Moves `1` and `−√2` are incommensurate. -/
theorem sqrt_two_example (N : Bool → ℕ)
    (h : ∑ t, (N t : ℝ) * (fun b : Bool => if b then (1 : ℝ) else -Real.sqrt 2) t = 0) : ∀ t, N t = 0 := by
  simp only [Fintype.sum_bool, ite_true, ite_false, Bool.false_eq_true, mul_one] at h
  have hf : N false = 0 := by
    by_contra hne
    have hpos : (0 : ℝ) < N false := by exact_mod_cast Nat.pos_of_ne_zero hne
    have hsq : Real.sqrt 2 = ((N true : ℚ) / (N false : ℚ) : ℚ) := by
      push_cast
      field_simp
      linarith
    exact irrational_sqrt_two ⟨_, hsq.symm⟩
  have ht : N true = 0 := by
    rw [hf] at h
    simp at h
    exact_mod_cast h
  intro t
  cases t
  · exact hf
  · exact ht

end KnifePoint

end

#print axioms KnifePoint.hits_zero
#print axioms KnifePoint.ae_point
#print axioms KnifePoint.no_return
#print axioms KnifePoint.sqrt_two_example
