import PooledLoop

/-! Stage 687 (draft): when the loop sustains itself.

"Self-sustaining" (LOOP_PLAN): along every path, total savings and installed capacity stay bounded away from zero
(the economy never dies out) and total savings stay bounded (it never explodes without real growth).

Conditions, on the setup family `P` (so on primitives):
- saving propensities between `a` and `b`: `a ≤ γ/(1+γ) ≤ b`;
- an income FLOOR: in every period equilibrium, total income before the pools is at least `α + g · (total savings)`
  (`α` is income not proportional to savings, e.g. the surplus share and claimant receipts; `g` a gross return);
- an income CEILING: total income is at most `M + G · (total savings)`;
- for capacity: equilibrium investment in project `j` is at least `ι` every period, depreciation `0 < d_j ≤ 1`.

(i)   `floor_rec`, `ceiling_rec`: `x_{t+1} ≥ α + ρ x_t` with `0 ≤ ρ < 1` gives `x_t ≥ min(x_0, α/(1−ρ))`;
      `x_{t+1} ≤ c + ρ x_t` gives `x_t ≤ max(x_0, c/(1−ρ))`.
(ii)  `sav_floor_step`, `savings_floor`: `Σ S' ≥ aα + ag Σ S` (pools only redistribute, 680), so with `ag < 1`
      total savings never fall below `min(Σ S_0, aα/(1 − ag))`, which is positive when `α > 0`.
(iii) `sav_ceiling_step`, `savings_ceiling`: with `bG < 1` total savings never exceed `max(Σ S_0, bM/(1 − bG))`.
(iv)  `cap_floor_step`, `capacity_floor`: capacity of `j` never falls below `min(X_0, (1−d)ι/d)`.
(v)   `floor_needed`: without the income floor (`α = 0`) and with `ag < 1`, savings can decay to zero
      (`x_t = (ag)^t x_0` satisfies the recursion and tends to 0): depreciation and consumption outrun reinvestment.

Not claimed: that 507 setups satisfy the income floor or the investment floor from primitives (the floor needs
income not proportional to savings, e.g. a positive surplus share `ς` with positive surplus; OPEN in general);
growth (the bounds are levels, not rates). With `ag ≥ 1` savings never fall, by the same step.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set Filter Topology

namespace SelfSustaining
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle FullCycle InstalledCapital JointLoop
  PooledLoop

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- (i) A floor for `x_{t+1} ≥ α + ρ x_t`. -/
theorem floor_rec {x : ℕ → ℝ} {α ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hx : ∀ t, α + ρ * x t ≤ x (t + 1)) (t : ℕ) : min (x 0) (α / (1 - ρ)) ≤ x t := by
  induction t with
  | zero => exact min_le_left _ _
  | succ n ih =>
      refine le_trans ?_ (hx n)
      have h1 : 0 < 1 - ρ := by linarith
      have h2 : min (x 0) (α / (1 - ρ)) * (1 - ρ) ≤ α := by
        calc min (x 0) (α / (1 - ρ)) * (1 - ρ) ≤ α / (1 - ρ) * (1 - ρ) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) h1.le
          _ = α := div_mul_cancel₀ _ h1.ne'
      nlinarith [mul_le_mul_of_nonneg_left ih hρ0, h2]

/-- (i) A ceiling for `x_{t+1} ≤ c + ρ x_t`. -/
theorem ceiling_rec {x : ℕ → ℝ} {c ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hx : ∀ t, x (t + 1) ≤ c + ρ * x t) (t : ℕ) : x t ≤ max (x 0) (c / (1 - ρ)) := by
  induction t with
  | zero => exact le_max_left _ _
  | succ n ih =>
      refine le_trans (hx n) ?_
      have h1 : 0 < 1 - ρ := by linarith
      have h2 : c ≤ max (x 0) (c / (1 - ρ)) * (1 - ρ) := by
        calc c = c / (1 - ρ) * (1 - ρ) := (div_mul_cancel₀ _ h1.ne').symm
          _ ≤ max (x 0) (c / (1 - ρ)) * (1 - ρ) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) h1.le
      nlinarith [mul_le_mul_of_nonneg_left ih hρ0, h2]

/-- (ii) One-period floor on total savings. -/
theorem sav_floor_step [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} {a α g : ℝ}
    (ha : 0 ≤ a) (hγ : ∀ X h, a ≤ (P X).γ h / (1 + (P X).γ h))
    (hInc : ∀ X (S : Hh → ℝ) (H : Hh → J → ℝ) q u s, Eqm (eco (P X)) S q u → (∀ h j, 0 ≤ H h j) →
      α + g * ∑ h, S h ≤ ∑ h, finc2 (P X) H q u h s)
    {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx} (hH : ∀ h j, 0 ≤ p.2 h j) (hs : PStep P d p s p') :
    a * α + (a * g) * ∑ h, p.1 h ≤ ∑ h, p'.1 h := by
  obtain ⟨q, u, e, hS, _⟩ := hs
  have h1 : a * ∑ h, final2 (P (Xc p.2)) p.2 q u h s ≤ ∑ h, p'.1 h := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [hS h, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (hγ _ h) (final2_pos e hH h s).le
  rw [pools2_balance] at h1
  have h2 := mul_le_mul_of_nonneg_left (hInc _ _ _ _ _ s e hH) ha
  have h3 : a * (α + g * ∑ h, p.1 h) = a * α + (a * g) * ∑ h, p.1 h := by ring
  linarith

/-- (ii) Total savings stay above a positive floor along every path. -/
theorem savings_floor [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} {a α g : ℝ}
    (ha : 0 ≤ a) (hg : 0 ≤ g) (hag : a * g < 1) (hγ : ∀ X h, a ≤ (P X).γ h / (1 + (P X).γ h))
    (hInc : ∀ X (S : Hh → ℝ) (H : Hh → J → ℝ) q u s, Eqm (eco (P X)) S q u → (∀ h j, 0 ≤ H h j) →
      α + g * ∑ h, S h ≤ ∑ h, finc2 (P X) H q u h s)
    {ω : ℕ → Sx} {Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ)}
    (hstep : ∀ t, PStep P d (Pa t) (ω t) (Pa (t + 1))) (hH : ∀ t h j, 0 ≤ (Pa t).2 h j) (t : ℕ) :
    min (∑ h, (Pa 0).1 h) (a * α / (1 - a * g)) ≤ ∑ h, (Pa t).1 h :=
  floor_rec (x := fun t => ∑ h, (Pa t).1 h) (mul_nonneg ha hg) hag
    (fun t => sav_floor_step ha hγ hInc (hH t) (hstep t)) t

/-- (ii) The floor is positive. -/
theorem floor_pos {x0 α ρ : ℝ} (hx0 : 0 < x0) (hα : 0 < α) (hρ1 : ρ < 1) :
    0 < min x0 (α / (1 - ρ)) :=
  lt_min hx0 (div_pos hα (by linarith))

/-- (iii) One-period ceiling on total savings. -/
theorem sav_ceiling_step [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} {b M G : ℝ}
    (hb : 0 ≤ b) (hγ : ∀ X h, (P X).γ h / (1 + (P X).γ h) ≤ b)
    (hInc : ∀ X (S : Hh → ℝ) (H : Hh → J → ℝ) q u s, Eqm (eco (P X)) S q u → (∀ h j, 0 ≤ H h j) →
      ∑ h, finc2 (P X) H q u h s ≤ M + G * ∑ h, S h)
    {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx} (hH : ∀ h j, 0 ≤ p.2 h j) (hs : PStep P d p s p') :
    ∑ h, p'.1 h ≤ b * M + (b * G) * ∑ h, p.1 h := by
  obtain ⟨q, u, e, hS, _⟩ := hs
  have h1 : ∑ h, p'.1 h ≤ b * ∑ h, final2 (P (Xc p.2)) p.2 q u h s := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [hS h, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (hγ _ h) (final2_pos e hH h s).le
  rw [pools2_balance] at h1
  have h2 := mul_le_mul_of_nonneg_left (hInc _ _ _ _ _ s e hH) hb
  have h3 : b * (M + G * ∑ h, p.1 h) = b * M + (b * G) * ∑ h, p.1 h := by ring
  linarith

/-- (iii) Total savings stay bounded along every path. -/
theorem savings_ceiling [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} {b M G : ℝ}
    (hb : 0 ≤ b) (hG : 0 ≤ G) (hbG : b * G < 1) (hγ : ∀ X h, (P X).γ h / (1 + (P X).γ h) ≤ b)
    (hInc : ∀ X (S : Hh → ℝ) (H : Hh → J → ℝ) q u s, Eqm (eco (P X)) S q u → (∀ h j, 0 ≤ H h j) →
      ∑ h, finc2 (P X) H q u h s ≤ M + G * ∑ h, S h)
    {ω : ℕ → Sx} {Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ)}
    (hstep : ∀ t, PStep P d (Pa t) (ω t) (Pa (t + 1))) (hH : ∀ t h j, 0 ≤ (Pa t).2 h j) (t : ℕ) :
    ∑ h, (Pa t).1 h ≤ max (∑ h, (Pa 0).1 h) (b * M / (1 - b * G)) :=
  ceiling_rec (x := fun t => ∑ h, (Pa t).1 h) (mul_nonneg hb hG) hbG
    (fun t => sav_ceiling_step hb hγ hInc (hH t) (hstep t)) t

/-- (iv) One-period floor on capacity. -/
theorem cap_floor_step {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} {j : J} {ι : ℝ} (hd1 : d j ≤ 1)
    (hInv : ∀ X (S : Hh → ℝ) q u, Eqm (eco (P X)) S q u → ι ≤ ∑ h, u h j)
    {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx} (hs : PStep P d p s p') :
    (1 - d j) * ι + (1 - d j) * Xc p.2 j ≤ Xc p'.2 j := by
  obtain ⟨q, u, e, _, hm⟩ := hs
  rw [capacity_law hm j, mul_add]
  have := mul_le_mul_of_nonneg_left (hInv _ _ _ _ e) (sub_nonneg.2 hd1)
  linarith

/-- (iv) Capacity stays above a positive floor along every path. -/
theorem capacity_floor {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} {j : J} {ι : ℝ}
    (hd0 : 0 < d j) (hd1 : d j ≤ 1)
    (hInv : ∀ X (S : Hh → ℝ) q u, Eqm (eco (P X)) S q u → ι ≤ ∑ h, u h j)
    {ω : ℕ → Sx} {Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ)}
    (hstep : ∀ t, PStep P d (Pa t) (ω t) (Pa (t + 1))) (t : ℕ) :
    min (Xc (Pa 0).2 j) ((1 - d j) * ι / (1 - (1 - d j))) ≤ Xc (Pa t).2 j :=
  floor_rec (x := fun t => Xc (Pa t).2 j) (sub_nonneg.2 hd1) (by linarith)
    (fun t => cap_floor_step hd1 hInv (hstep t)) t

/-- (v) Without an income floor, savings can die out. -/
theorem floor_needed {ρ x0 : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∀ t, 0 + ρ * (ρ ^ t * x0) ≤ ρ ^ (t + 1) * x0) ∧
      Tendsto (fun t : ℕ => ρ ^ t * x0) atTop (𝓝 0) := by
  refine ⟨fun t => le_of_eq (by ring), ?_⟩
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const x0

end SelfSustaining

end

#print axioms SelfSustaining.savings_floor
#print axioms SelfSustaining.savings_ceiling
#print axioms SelfSustaining.capacity_floor
#print axioms SelfSustaining.floor_needed
