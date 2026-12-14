import IncomeFloor

/-! Stage 709 (draft): the investment floor when EVERY project has positive unit cost (688's open item).

688 derived the floor on new capacity from a COSTLESS project (`c_{j0} = 0`) and recorded the all-positive-cost case
as holding "only above a threshold": the worry was that at low savings prices fall to cost and investment stops.
That worry is wrong in equilibrium. Savings must be spent on new units (`Σ_h S_h = Σ_j q_j X_j`, 688
`budget_sum`), so prices rise until they are; investment cannot stop while savings are positive. The floor holds
at every savings level, with a constant set by the highest unit cost.

(i)   `qX_le`: off capacity (`X_j < K_j`) supply is `X_j = θ_j max(q_j − c_j, 0)`, so the value of new units is at
      most `c_j X_j + X_j²/θ_j`.
(ii)  `cap_floor`: with unit costs at most `cm > 0`, `θ_j ≥ θ0 > 0` and `K_j ≥ K0`, total new capacity satisfies
      `ΣX ≥ min(ΣS/(2 cm), min(θ0 cm, K0))`. Either some project is at capacity (`ΣX ≥ K0`), or
      `ΣS ≤ cm ΣX + (ΣX)²/θ0`, which is impossible if `ΣX` is below both `ΣS/(2cm)` and `θ0 cm`.
(iii) `sav_step_cost`, `self_sustaining_cost`: 688's one-period inequality and savings floor with
      `b = 1/(2 cm)` and cap `min(θ0 cm, K0)` in place of 688's costless-project constants. If
      `a (1 + μ/(2 cm)) ≥ 1`, aggregate savings never fall below `min(ΣS_0, 2 cm · min(θ0 cm, K0)) > 0`.

So the threshold in 688's note is removed: self-sustaining holds from primitives with all costs positive. The
condition now reads: saving propensity times (1 + margin / (2 × highest unit cost)) is at least one. 688's margin
condition already requires every project to cover its cost with margin `μ`, so no new primitive is needed beyond
`cm` (bounded costs).
Status: PROVED (REPL-checked 2026-12-01, no sorry). -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace CostFloor
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle ControlCycle ClaimsCycle FullCycle
  InstalledCapital JointLoop PooledLoop SelfSustaining IncomeFloor

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- (i) Off capacity, the value of new units is at most cost plus the supply-curve term. -/
lemma qX_le {θ K c q X : ℝ} (hθ : 0 < θ) (hX : X = supplyC θ K c q) (hXK : X < K) :
    q * X ≤ c * X + X ^ 2 / θ := by
  unfold supplyC at hX
  have hX' : X = θ * max (q - c) 0 := by
    rcases min_choice (θ * max (q - c) 0) K with h | h
    · rw [hX, h]
    · rw [hX, h] at hXK; exact absurd hXK (lt_irrefl _)
  rcases le_total q c with hqc | hqc
  · rw [max_eq_right (by linarith)] at hX'
    rw [hX']; simp
  · rw [max_eq_left (by linarith)] at hX'
    have hq : q = c + X / θ := by rw [hX', mul_div_cancel_left₀ _ hθ.ne']; ring
    rw [hq]; apply le_of_eq; ring

/-- (ii) The capacity floor with positive costs. -/
theorem cap_floor {Q : Setup Sx J Hh} {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : Eqm (eco Q) S q u) {cm θ0 K0 : ℝ} (hcm : 0 < cm) (hθ0 : 0 < θ0)
    (hc : ∀ j, (eco Q).c j ≤ cm) (hθ : ∀ j, θ0 ≤ (eco Q).θ j) (hK : ∀ j, K0 ≤ (eco Q).K j) :
    min (1 / (2 * cm) * ∑ h, S h) (min (θ0 * cm) K0) ≤ ∑ j, ∑ h, u h j := by
  set T := ∑ j, ∑ h, u h j with hT
  have hX0 : ∀ j, 0 ≤ ∑ h, u h j := X_nonneg e
  have hle : ∀ j, ∑ h, u h j ≤ T := fun j =>
    Finset.single_le_sum (fun k _ => hX0 k) (Finset.mem_univ j)
  by_cases hcap : ∃ j, (eco Q).K j ≤ ∑ h, u h j
  · obtain ⟨j, hj⟩ := hcap
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((hK j).trans (hj.trans (hle j))))
  · push Not at hcap
    have hj : ∀ j, q j * ∑ h, u h j ≤ cm * ∑ h, u h j + (∑ h, u h j) * T / θ0 := fun j => by
      have a := qX_le ((eco Q).hθ j) (e.clears j) (hcap j)
      have b := mul_le_mul_of_nonneg_right (hc j) (hX0 j)
      have c : (∑ h, u h j) ^ 2 / (eco Q).θ j ≤ (∑ h, u h j) * T / θ0 := by
        rw [sq]
        exact div_le_div₀ (mul_nonneg (hX0 j) ((hX0 j).trans (hle j)))
          (mul_le_mul_of_nonneg_left (hle j) (hX0 j)) hθ0 (hθ j)
      linarith
    have hSum : ∑ h, S h ≤ cm * T + T * T / θ0 := by
      rw [budget_sum e]
      calc ∑ j, q j * ∑ h, u h j ≤ ∑ j, (cm * ∑ h, u h j + (∑ h, u h j) * T / θ0) :=
            Finset.sum_le_sum fun j _ => hj j
        _ = cm * T + T * T / θ0 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul]
    by_contra hlt
    push Not at hlt
    have h1 : T < 1 / (2 * cm) * ∑ h, S h := lt_of_lt_of_le hlt (min_le_left _ _)
    have h2 : T < θ0 * cm := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => hX0 j
    have h3 : T * T / θ0 ≤ T * cm := by
      rw [div_le_iff₀ hθ0]; nlinarith
    have h4 : 2 * cm * T < ∑ h, S h := by
      have := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < 2 * cm)
      rwa [← mul_assoc, mul_one_div_cancel (by positivity : (2 * cm) ≠ 0), one_mul] at this
    linarith

/-- Primitive conditions without a costless project. -/
structure PrimC (P : (J → ℝ) → Setup Sx J Hh) (z0 μ cm θ0 K0 : ℝ) : Prop where
  hz0 : 0 ≤ z0
  hz : ∀ X h s, z0 ≤ (P X).C.z h s
  hμ : 0 ≤ μ
  prof : ∀ X s j, (eco (P X)).c j + (eco (P X)).K j / (2 * (eco (P X)).θ j) + μ ≤
    z0 * min ((eco (P X)).R s j) (altNet (P X) s j)
  hcm : 0 < cm
  hc : ∀ X j, (eco (P X)).c j ≤ cm
  hθ0 : 0 < θ0
  hθ : ∀ X j, θ0 ≤ (eco (P X)).θ j
  hK0 : 0 ≤ K0
  hK : ∀ X j, K0 ≤ (eco (P X)).K j

/-- (iii) One period, all costs positive. -/
theorem sav_step_cost [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} {a : ℝ}
    {z0 μ cm θ0 K0 : ℝ} (hP : PrimC P z0 μ cm θ0 K0)
    (ha : 0 ≤ a) (hγ : ∀ X h, a ≤ (P X).γ h / (1 + (P X).γ h))
    {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx} (hH : ∀ h j, 0 ≤ p.2 h j)
    (hs : PStep P d p s p') :
    a * (∑ h, p.1 h + μ * min (1 / (2 * cm) * ∑ h, p.1 h) (min (θ0 * cm) K0)) ≤ ∑ h, p'.1 h := by
  obtain ⟨q, u, e, hS, _⟩ := hs
  set Q := P (Xc p.2)
  have h1 : a * ∑ h, final2 Q p.2 q u h s ≤ ∑ h, p'.1 h := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [hS h, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (hγ _ h) (final2_pos e hH h s).le
  rw [pools2_balance] at h1
  have hI := agg_income_floor e hH s hP.hz0 (hP.hz _ · s) (hP.prof _ s)
  have hX := cap_floor e hP.hcm hP.hθ0 (hP.hc _) (hP.hθ _) (hP.hK _)
  have h2 : ∑ h, p.1 h + μ * min (1 / (2 * cm) * ∑ h, p.1 h) (min (θ0 * cm) K0) ≤
      ∑ h, finc2 Q p.2 q u h s := by
    have := mul_le_mul_of_nonneg_left hX hP.hμ
    linarith
  exact (mul_le_mul_of_nonneg_left h2 ha).trans h1

/-- (iii) Self-sustaining with all costs positive. -/
theorem self_sustaining_cost [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} {a : ℝ}
    {z0 μ cm θ0 K0 : ℝ} (hP : PrimC P z0 μ cm θ0 K0)
    (ha : 0 ≤ a) (hγ : ∀ X h, a ≤ (P X).γ h / (1 + (P X).γ h))
    (hab : 1 ≤ a * (1 + μ * (1 / (2 * cm))))
    {Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ)} {ω : ℕ → Sx}
    (hstep : ∀ t, PStep P d (Pa t) (ω t) (Pa (t + 1)))
    (hpos : ∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) (t : ℕ) :
    min (∑ h, (Pa 0).1 h) (min (θ0 * cm) K0 / (1 / (2 * cm))) ≤ ∑ h, (Pa t).1 h :=
  grow_rec (x := fun t => ∑ h, (Pa t).1 h) ha hP.hμ (by have := hP.hcm; positivity)
    (le_min (mul_nonneg hP.hθ0.le hP.hcm.le) hP.hK0)
    (Finset.sum_nonneg fun h _ => ((hpos 0).1 h).le) hab
    (fun t => sav_step_cost hP ha hγ (hpos t).2 (hstep t)) t

end CostFloor

end

#print axioms CostFloor.cap_floor
#print axioms CostFloor.self_sustaining_cost
