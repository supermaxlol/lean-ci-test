import SelfSustaining

/-! Stage 688 (draft): the income floor and the investment floor from primitives.

Stage 687 (`SelfSustaining`) bounded aggregate savings from below ASSUMING an income floor (`hInc`) and an
investment floor (`hInv`). Here both come from the primitives of the setup, and the floor on savings follows.

Notation for one period at setup `Q` (economy `E = eco Q`, alternative design `B = altNet Q`), savings `S`,
new units `u`, new capacity `X_j = Σ_h u h j`, `N` households.

(i)   `budget_sum`, `surplus_eq`: total savings equal the value of new units, `Σ S = Σ_j q_j X_j`, so the
      founders' surplus is `Σ S − Σ_j realCost_j`.
(ii)  `agg_income_floor` (income floor from primitives): if every project, run under the WORSE of its two
      designs and after private losses (`z ≥ z0`), covers its cost at capacity with margin `μ`,
      `c_j + K_j/(2θ_j) + μ ≤ z0 · min(R_sj, B_sj)`, then
      `Σ S + μ Σ_j X_j ≤ Σ_h finc2_h`  (total income before the pools ≥ total savings + margin on new capacity).
      The claims pool and the voted pool only redistribute (680 `pools2_balance`), so this is resources after both.
(iii) `price_floor`: with payoffs bounded by `Rm` and capacities by `Kt` in total, every price is at least
      `κ · S_h` for every household, where `κ · Rm · Kt ≤ Σ_s π_hs R_sj` (Kelly first-order condition, 495).
(iv)  `invest_floor` (investment floor from primitives): a project with no unit cost (`c_j = 0`) gets new capacity
      `X_j ≥ min(θ_j · κ · ΣS/N, K_j)`.
(v)   `sav_step_prim`: combining, with saving propensity at least `a`, one period gives
      `a (ΣS + μ · min(b ΣS, K0)) ≤ ΣS'`, `b = θ0 κ / N`.
(vi)  `grow_rec`, `self_sustaining`: if `a (1 + μ b) ≥ 1`, aggregate savings never fall below
      `min(ΣS_0, K0/b) > 0`, along every path and every sequence of states.

So the economy is self-sustaining from primitives: the floor is not supplied from outside. The condition says the
saving propensity times the gross return on the marginal unit of the costless project, at small scale, is at least 1.
Not claimed here: a floor when every project has positive unit cost (proved separately in 709 `CostFloor`, at every
savings level: savings must be spent on new units, so investment cannot stop); bounds on the
EFFORT/CLAIMS transforms beyond what the hypotheses state about `eco Q` and `altNet Q` (they are stated on the
transformed payoffs, which the setup determines); a floor state by state for each household (the bound is aggregate).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace IncomeFloor
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle ControlCycle ClaimsCycle FullCycle
  InstalledCapital JointLoop PooledLoop SelfSustaining

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

section period
variable {Q : Setup Sx J Hh} {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}

lemma u_nonneg (e : Eqm (eco Q) S q u) (h : Hh) (j : J) : 0 ≤ u h j := (e.kelly h).nonneg j

lemma X_le_K (e : Eqm (eco Q) S q u) (j : J) : ∑ h, u h j ≤ (eco Q).K j := by
  rw [e.clears j]; exact min_le_right _ _

lemma X_nonneg (e : Eqm (eco Q) S q u) (j : J) : 0 ≤ ∑ h, u h j :=
  Finset.sum_nonneg fun h _ => u_nonneg e h j

lemma u_le_K (e : Eqm (eco Q) S q u) (h : Hh) (j : J) : u h j ≤ (eco Q).K j :=
  (Finset.single_le_sum (fun k _ => u_nonneg e k j) (Finset.mem_univ h)).trans (X_le_K e j)

/-- (i) Total savings equal the value of new units. -/
theorem budget_sum (e : Eqm (eco Q) S q u) : ∑ h, S h = ∑ j, q j * ∑ h, u h j := by
  have : ∀ h, S h = ∑ j, q j * u h j := fun h => ((e.kelly h).budget).symm
  simp only [this, Finset.mul_sum]
  exact Finset.sum_comm

/-- (i) The surplus is savings net of real cost. -/
theorem surplus_eq (e : Eqm (eco Q) S q u) :
    surplus (eco Q) q u = ∑ h, S h - ∑ j, realCost (eco Q) u j := by
  unfold surplus
  rw [Finset.sum_sub_distrib, budget_sum e]

lemma realCost_le (e : Eqm (eco Q) S q u) (j : J) :
    realCost (eco Q) u j ≤ ((eco Q).c j + (eco Q).K j / (2 * (eco Q).θ j)) * ∑ h, u h j := by
  have hX0 := X_nonneg e j
  have hXK := X_le_K e j
  have hθ : 0 < 2 * (eco Q).θ j := by linarith [(eco Q).hθ j]
  unfold realCost
  have h1 : (∑ h, u h j) ^ 2 / (2 * (eco Q).θ j) ≤ (eco Q).K j * (∑ h, u h j) / (2 * (eco Q).θ j) :=
    div_le_div_of_nonneg_right (by nlinarith) hθ.le
  have h2 : ((eco Q).c j + (eco Q).K j / (2 * (eco Q).θ j)) * ∑ h, u h j
      = (eco Q).c j * ∑ h, u h j + (eco Q).K j * (∑ h, u h j) / (2 * (eco Q).θ j) := by ring
  linarith

omit [Fintype Sx] [Fintype J] in
lemma tilt_ge_min {R B : Sx → J → ℝ} {a : J → ℝ} (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (s : Sx) (j : J) :
    min (R s j) (B s j) ≤ tilt R B a s j := by
  have h1 := min_le_left (R s j) (B s j)
  have h2 := min_le_right (R s j) (B s j)
  unfold tilt
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (ha j).2),
    mul_le_mul_of_nonneg_left h2 (ha j).1]

lemma cinc_le_finc2 (e : Eqm (eco Q) S q u) {H : Hh → J → ℝ} (hH : ∀ h j, 0 ≤ H h j) (h : Hh) (s : Sx) :
    cinc (eco Q) (altNet Q) Q.C.z q u h s ≤ finc2 Q H q u h s := by
  unfold finc2 finc
  have h1 : 0 ≤ Q.C.ρ h * ∑ j, paidT Q q u s j * ∑ k, u k j :=
    mul_nonneg (Q.C.hρ h) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (paidT_nonneg Q q u s j) (X_nonneg e j))
  have h2 : 0 ≤ Q.C.z h s * instOut Q H q u h s :=
    mul_nonneg (Q.C.hz h s).le (instOut_nonneg Q hH q u h s)
  linarith

/-- (ii) The income floor from primitives. -/
theorem agg_income_floor (e : Eqm (eco Q) S q u) {H : Hh → J → ℝ} (hH : ∀ h j, 0 ≤ H h j) (s : Sx)
    {z0 μ : ℝ} (_hz0 : 0 ≤ z0) (hz : ∀ h, z0 ≤ Q.C.z h s)
    (hProf : ∀ j, (eco Q).c j + (eco Q).K j / (2 * (eco Q).θ j) + μ ≤
      z0 * min ((eco Q).R s j) (altNet Q s j)) :
    ∑ h, S h + μ * ∑ j, ∑ h, u h j ≤ ∑ h, finc2 Q H q u h s := by
  set m : J → ℝ := fun j => min ((eco Q).R s j) (altNet Q s j) with hm
  have hm0 : ∀ j, 0 ≤ m j := fun j => le_min ((eco Q).hR s j) (altNet_nonneg Q s j)
  -- each household's portfolio payoff is at least the worse-design payoff
  have hW : ∀ h, z0 * ∑ j, m j * u h j ≤
      Q.C.z h s * W (tilt (eco Q).R (altNet Q) (control (eco Q) (altNet Q) Q.C.z q u)) (u h) s := by
    intro h
    have h1 : ∑ j, m j * u h j ≤
        W (tilt (eco Q).R (altNet Q) (control (eco Q) (altNet Q) Q.C.z q u)) (u h) s :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (tilt_ge_min (fun j => control_mem _ _ _ _ _ j) s j) (u_nonneg e h j)
    have h0 : 0 ≤ ∑ j, m j * u h j := Finset.sum_nonneg fun j _ => mul_nonneg (hm0 j) (u_nonneg e h j)
    calc z0 * ∑ j, m j * u h j ≤ Q.C.z h s * ∑ j, m j * u h j := mul_le_mul_of_nonneg_right (hz h) h0
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Q.C.hz h s).le
  have hsum : ∑ h, cinc (eco Q) (altNet Q) Q.C.z q u h s =
      ∑ h, Q.C.z h s * W (tilt (eco Q).R (altNet Q) (control (eco Q) (altNet Q) Q.C.z q u)) (u h) s
        + surplus (eco Q) q u := by
    unfold cinc
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, (eco Q).hς1, one_mul]
  have hswap : ∑ h, z0 * ∑ j, m j * u h j = ∑ j, z0 * m j * ∑ h, u h j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => by ring
  have hcost : ∑ j, realCost (eco Q) u j + μ * ∑ j, ∑ h, u h j ≤ ∑ j, z0 * m j * ∑ h, u h j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := realCost_le e j
    have h2 := mul_le_mul_of_nonneg_right (hProf j) (X_nonneg e j)
    have h3 : ((eco Q).c j + (eco Q).K j / (2 * (eco Q).θ j) + μ) * ∑ h, u h j
        = ((eco Q).c j + (eco Q).K j / (2 * (eco Q).θ j)) * ∑ h, u h j + μ * ∑ h, u h j := by ring
    have h4 : z0 * min ((eco Q).R s j) (altNet Q s j) * ∑ h, u h j = z0 * m j * ∑ h, u h j := rfl
    linarith
  have hA : ∑ h, z0 * ∑ j, m j * u h j ≤
      ∑ h, Q.C.z h s * W (tilt (eco Q).R (altNet Q) (control (eco Q) (altNet Q) Q.C.z q u)) (u h) s :=
    Finset.sum_le_sum fun h _ => hW h
  have hB : ∑ h, cinc (eco Q) (altNet Q) Q.C.z q u h s ≤ ∑ h, finc2 Q H q u h s :=
    Finset.sum_le_sum fun h _ => cinc_le_finc2 e hH h s
  rw [surplus_eq e] at hsum
  linarith

/-- (iii) Every price is at least `κ S_h`. -/
theorem price_floor (e : Eqm (eco Q) S q u) {Rm Kt κ : ℝ} (hRm : ∀ s k, (eco Q).R s k ≤ Rm)
    (hKt : ∑ k, (eco Q).K k ≤ Kt) (_hκ0 : 0 ≤ κ) (h : Hh) (hS : 0 < S h) (j : J)
    (hκ : κ * (Rm * Kt) ≤ ∑ s, (eco Q).π h s * (eco Q).R s j) : κ * S h ≤ q j := by
  have hk := e.kelly h
  -- wealth is bounded by `Rm · Kt`
  have hWb : ∀ s, W (eco Q).R (u h) s ≤ Rm * Kt := fun s => by
    have hRm0 : 0 ≤ Rm := ((eco Q).hR s j).trans (hRm s j)
    calc W (eco Q).R (u h) s = ∑ k, (eco Q).R s k * u h k := rfl
      _ ≤ ∑ k, Rm * (eco Q).K k := Finset.sum_le_sum fun k _ =>
          mul_le_mul (hRm s k) (u_le_K e h k) (u_nonneg e h k) hRm0
      _ = Rm * ∑ k, (eco Q).K k := by rw [Finset.mul_sum]
      _ ≤ Rm * Kt := mul_le_mul_of_nonneg_left hKt hRm0
  obtain ⟨s0⟩ : Nonempty Sx := by
    obtain ⟨s, _⟩ := (eco Q).hpay j; exact ⟨s⟩
  have hWb0 : 0 < Rm * Kt := lt_of_lt_of_le (hk.wpos s0) (hWb s0)
  have h1 : (∑ s, (eco Q).π h s * (eco Q).R s j) / (Rm * Kt) ≤
      ∑ s, (eco Q).π h s * (eco Q).R s j / W (eco Q).R (u h) s := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun s _ => div_le_div_of_nonneg_left
      (mul_nonneg ((eco Q).hπ h s).le ((eco Q).hR s j)) (hk.wpos s) (hWb s)
  have h2 : κ ≤ (∑ s, (eco Q).π h s * (eco Q).R s j) / (Rm * Kt) := by
    rw [le_div_iff₀ hWb0]; exact hκ
  have h3 : resv ((eco Q).π h) (eco Q).R (S h) (u h) j ≤ q j := hk.foc_le j
  unfold resv at h3
  calc κ * S h ≤ (∑ s, (eco Q).π h s * (eco Q).R s j / W (eco Q).R (u h) s) * S h :=
        mul_le_mul_of_nonneg_right (h2.trans h1) hS.le
    _ = S h * ∑ s, (eco Q).π h s * (eco Q).R s j / W (eco Q).R (u h) s := mul_comm _ _
    _ ≤ q j := h3

/-- (iv) The investment floor from primitives for a project with no unit cost. -/
theorem invest_floor [Nonempty Hh] (e : Eqm (eco Q) S q u) {Rm Kt κ : ℝ}
    (hRm : ∀ s k, (eco Q).R s k ≤ Rm) (hKt : ∑ k, (eco Q).K k ≤ Kt) (hκ0 : 0 ≤ κ)
    (hS : ∀ h, 0 < S h) {j : J} (hc : (eco Q).c j = 0)
    (hκ : ∀ h, κ * (Rm * Kt) ≤ ∑ s, (eco Q).π h s * (eco Q).R s j) :
    min ((eco Q).θ j * (κ * ((∑ h, S h) / Fintype.card Hh))) ((eco Q).K j) ≤ ∑ h, u h j := by
  have hN : (0 : ℝ) < Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  -- some household holds at least the average saving
  obtain ⟨h, _, hh⟩ : ∃ h ∈ (Finset.univ : Finset Hh), (∑ k, S k) / Fintype.card Hh ≤ S h := by
    refine Finset.exists_le_of_sum_le Finset.univ_nonempty ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN.ne']
  have hq : κ * ((∑ k, S k) / Fintype.card Hh) ≤ q j :=
    (mul_le_mul_of_nonneg_left hh hκ0).trans (price_floor e hRm hKt hκ0 h (hS h) j (hκ h))
  rw [e.clears j]
  unfold supplyC
  refine min_le_min_right _ ?_
  rw [hc, sub_zero]
  exact mul_le_mul_of_nonneg_left (hq.trans (le_max_left _ _)) ((eco Q).hθ j).le

end period

/-- (vi) A floor for `x_{t+1} ≥ a (x_t + μ min(b x_t, K0))` when `a (1 + μ b) ≥ 1`. -/
theorem grow_rec {x : ℕ → ℝ} {a μ b K0 : ℝ} (ha : 0 ≤ a) (hμ : 0 ≤ μ) (hb : 0 < b) (hK0 : 0 ≤ K0)
    (hx0 : 0 ≤ x 0) (hab : 1 ≤ a * (1 + μ * b))
    (hx : ∀ t, a * (x t + μ * min (b * x t) K0) ≤ x (t + 1)) (t : ℕ) :
    min (x 0) (K0 / b) ≤ x t := by
  have hL0 : 0 ≤ min (x 0) (K0 / b) := le_min hx0 (div_nonneg hK0 hb.le)
  have hbL : b * min (x 0) (K0 / b) ≤ K0 :=
    calc b * min (x 0) (K0 / b) ≤ b * (K0 / b) := mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le
      _ = K0 := mul_div_cancel₀ K0 hb.ne'
  induction t with
  | zero => exact min_le_left _ _
  | succ n ih =>
      refine le_trans ?_ (hx n)
      have h1 : min (b * min (x 0) (K0 / b)) K0 ≤ min (b * x n) K0 :=
        min_le_min_right K0 (mul_le_mul_of_nonneg_left ih hb.le)
      rw [min_eq_left hbL] at h1
      have h3 : min (x 0) (K0 / b) + μ * (b * min (x 0) (K0 / b)) ≤ x n + μ * min (b * x n) K0 :=
        add_le_add ih (mul_le_mul_of_nonneg_left h1 hμ)
      calc min (x 0) (K0 / b) ≤ a * (1 + μ * b) * min (x 0) (K0 / b) := le_mul_of_one_le_left hL0 hab
        _ = a * (min (x 0) (K0 / b) + μ * (b * min (x 0) (K0 / b))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 ha

/-- Primitive conditions on the setup family. -/
structure Prim (P : (J → ℝ) → Setup Sx J Hh) (j0 : J) (z0 μ Rm Kt κ θ0 K0 : ℝ) : Prop where
  hz0 : 0 ≤ z0
  hz : ∀ X h s, z0 ≤ (P X).C.z h s
  hμ : 0 ≤ μ
  prof : ∀ X s j, (eco (P X)).c j + (eco (P X)).K j / (2 * (eco (P X)).θ j) + μ ≤
    z0 * min ((eco (P X)).R s j) (altNet (P X) s j)
  hRm : ∀ X s k, (eco (P X)).R s k ≤ Rm
  hKt : ∀ X, ∑ k, (eco (P X)).K k ≤ Kt
  hκ0 : 0 ≤ κ
  hκ : ∀ X h, κ * (Rm * Kt) ≤ ∑ s, (eco (P X)).π h s * (eco (P X)).R s j0
  hc0 : ∀ X, (eco (P X)).c j0 = 0
  hθ0 : 0 ≤ θ0
  hθ : ∀ X, θ0 ≤ (eco (P X)).θ j0
  hK0 : 0 ≤ K0
  hK : ∀ X, K0 ≤ (eco (P X)).K j0

/-- (v) One period, from primitives. -/
theorem sav_step_prim [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} {a : ℝ} {j0 : J}
    {z0 μ Rm Kt κ θ0 K0 : ℝ} (hP : Prim P j0 z0 μ Rm Kt κ θ0 K0)
    (ha : 0 ≤ a) (hγ : ∀ X h, a ≤ (P X).γ h / (1 + (P X).γ h))
    {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx} (hS0 : ∀ h, 0 < p.1 h) (hH : ∀ h j, 0 ≤ p.2 h j)
    (hs : PStep P d p s p') :
    a * (∑ h, p.1 h + μ * min (θ0 * κ / Fintype.card Hh * ∑ h, p.1 h) K0) ≤ ∑ h, p'.1 h := by
  obtain ⟨q, u, e, hS, _⟩ := hs
  set Q := P (Xc p.2)
  have h1 : a * ∑ h, final2 Q p.2 q u h s ≤ ∑ h, p'.1 h := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [hS h, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (hγ _ h) (final2_pos e hH h s).le
  rw [pools2_balance] at h1
  have hI := agg_income_floor e hH s hP.hz0 (hP.hz _ · s) (hP.prof _ s)
  have hX := invest_floor e (hP.hRm _) (hP.hKt _) hP.hκ0 hS0 (hP.hc0 _) (hP.hκ _)
  have hN : (0 : ℝ) < Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  have hSum0 : 0 ≤ ∑ h, p.1 h := Finset.sum_nonneg fun h _ => (hS0 h).le
  -- the costless project's capacity
  have hX0 : min (θ0 * κ / Fintype.card Hh * ∑ h, p.1 h) K0 ≤ ∑ h, u h j0 := by
    refine le_trans ?_ hX
    refine min_le_min ?_ (hP.hK _)
    have e1 : θ0 * κ / Fintype.card Hh * ∑ h, p.1 h = θ0 * (κ * ((∑ h, p.1 h) / Fintype.card Hh)) := by
      field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_right (hP.hθ _)
      (mul_nonneg hP.hκ0 (div_nonneg hSum0 hN.le))
  have hXs : ∑ h, u h j0 ≤ ∑ j, ∑ h, u h j :=
    Finset.single_le_sum (fun j _ => X_nonneg e j) (Finset.mem_univ j0)
  have h2 : ∑ h, p.1 h + μ * min (θ0 * κ / Fintype.card Hh * ∑ h, p.1 h) K0 ≤
      ∑ h, finc2 Q p.2 q u h s := by
    have := mul_le_mul_of_nonneg_left (hX0.trans hXs) hP.hμ
    linarith
  exact (mul_le_mul_of_nonneg_left h2 ha).trans h1

/-- (vi) Self-sustaining: aggregate savings never fall below a positive floor fixed by primitives. -/
theorem self_sustaining [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} {a : ℝ} {j0 : J}
    {z0 μ Rm Kt κ θ0 K0 : ℝ} (hP : Prim P j0 z0 μ Rm Kt κ θ0 K0)
    (ha : 0 ≤ a) (hγ : ∀ X h, a ≤ (P X).γ h / (1 + (P X).γ h))
    (hb : 0 < θ0 * κ / Fintype.card Hh) (hab : 1 ≤ a * (1 + μ * (θ0 * κ / Fintype.card Hh)))
    {Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ)} {ω : ℕ → Sx}
    (hstep : ∀ t, PStep P d (Pa t) (ω t) (Pa (t + 1)))
    (hpos : ∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) (t : ℕ) :
    min (∑ h, (Pa 0).1 h) (K0 / (θ0 * κ / Fintype.card Hh)) ≤ ∑ h, (Pa t).1 h :=
  grow_rec (x := fun t => ∑ h, (Pa t).1 h) ha hP.hμ hb hP.hK0
    (Finset.sum_nonneg fun h _ => ((hpos 0).1 h).le) hab
    (fun t => sav_step_prim hP ha hγ (hpos t).1 (hpos t).2 (hstep t)) t

/-- The floor is positive. -/
theorem floor_pos' {x0 K0 b : ℝ} (hx0 : 0 < x0) (hK0 : 0 < K0) (hb : 0 < b) : 0 < min x0 (K0 / b) :=
  lt_min hx0 (div_pos hK0 hb)

end IncomeFloor

end

#print axioms IncomeFloor.agg_income_floor
#print axioms IncomeFloor.invest_floor
#print axioms IncomeFloor.self_sustaining
