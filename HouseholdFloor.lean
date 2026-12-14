import IncomeFloor

/-! Stage 778 (draft): a savings floor for each household (688's household-level item).

688 bounds AGGREGATE savings from below along every path. Its note leaves open "a floor state by state for each
household (the bound is aggregate)". The voted income pool turns the aggregate floor into a household one.

(i)   `after_ge`: pooling at rate `τ` leaves every household at least `τ` times mean resources.
(ii)  `sum_after`: the income pool only redistributes.
(iii) `hh_step`: in every period, each household's new savings are at least `a · τ_t / N` times aggregate new
      savings, where `τ_t` is the voted pooling rate and `a` the lower bound on saving propensities.
(iv)  `household_floor`: under 688's hypotheses, if every voted pooling rate along the path is at least `τ0 ≥ 0`,
      then from period 1 on every household's savings are at least `a · τ0 · F / N`, where `F > 0` is 688's
      aggregate floor.

Not claimed: a household floor with no lower bound on the voted rate. Without pooling, 607 (`ratio_zero_ae`, in
the share model) drives a non-contributing household's SHARE to zero, but a vanishing share does not by itself rule
out an absolute floor when aggregate savings grow, so that case stays OPEN.
Status: draft. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace HouseholdFloor
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle ControlCycle ClaimsCycle FullCycle
  InstalledCapital JointLoop PooledLoop SelfSustaining IncomeFloor

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

omit [Fintype Sx] in
/-- (i) Pooling leaves at least `τ` times the mean. -/
theorem after_ge {a Y : Sx → ℝ} {τ : ℝ} {s : Sx} (ha : 0 ≤ a s) (_hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    τ * Y s ≤ PoolVote.after a Y τ s := by
  unfold PoolVote.after
  have := mul_nonneg (sub_nonneg.2 hτ1) ha
  linarith

omit [Fintype Sx] in
/-- (ii) The income pool only redistributes. -/
theorem sum_after [Nonempty Hh] (y : Hh → Sx → ℝ) (τ : ℝ) (s : Sx) :
    ∑ h, PoolVote.after (y h) (PoolVote.mean y) τ s = ∑ h, y h s := by
  have hN : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold PoolVote.after PoolVote.mean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- (iii) One period: each household saves at least `a · τ / N` of aggregate savings. -/
theorem hh_step [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hγ : ∀ X h, a ≤ (P X).γ h / (1 + (P X).γ h))
    {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx} (hH : ∀ h j, 0 ≤ p.2 h j)
    (hs : PStep P d p s p') :
    ∃ q u, Eqm (eco (P (Xc p.2))) p.1 q u ∧ ∀ h,
      a * VotedCycle.rate (eco (P (Xc p.2))).π (fsettled2 (P (Xc p.2)) p.2 q u) * (∑ k, p'.1 k)
        / Fintype.card Hh ≤ p'.1 h := by
  obtain ⟨q, u, e, hS, _⟩ := hs
  refine ⟨q, u, e, fun h => ?_⟩
  set Q := P (Xc p.2) with hQ
  set y := fsettled2 Q p.2 q u with hy
  set τ := VotedCycle.rate (eco Q).π y with hτ
  have hypos : ∀ k t, 0 < y k t := fun k t => fsettled2_pos e hH k t
  have hτm := (VotedCycle.rate_undefeated (fun k t => ((eco Q).hπ k t).le) hypos).1
  have hN : (0 : ℝ) < Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  have hfin : ∀ k, final2 Q p.2 q u k s = PoolVote.after (y k) (PoolVote.mean y) τ s := fun k => rfl
  have hle : ∀ k, p'.1 k ≤ final2 Q p.2 q u k s := fun k => by
    rw [hS k]
    have hγk := Q.hγ k
    have hf := final2_pos e hH k s
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hsum : ∑ k, p'.1 k ≤ ∑ k, y k s := by
    calc ∑ k, p'.1 k ≤ ∑ k, final2 Q p.2 q u k s := Finset.sum_le_sum fun k _ => hle k
      _ = ∑ k, y k s := by simp only [hfin]; exact sum_after y τ s
  have hlow : a * final2 Q p.2 q u h s ≤ p'.1 h := by
    rw [hS h, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (hγ _ h) (final2_pos e hH h s).le
  have hpool : τ * PoolVote.mean y s ≤ final2 Q p.2 q u h s := by
    rw [hfin h]
    exact after_ge (hypos h s).le hτm.1 hτm.2
  have hmean : (∑ k, p'.1 k) / Fintype.card Hh ≤ PoolVote.mean y s := by
    unfold PoolVote.mean
    exact div_le_div_of_nonneg_right hsum hN.le
  calc a * τ * (∑ k, p'.1 k) / Fintype.card Hh
        = a * (τ * ((∑ k, p'.1 k) / Fintype.card Hh)) := by ring
    _ ≤ a * (τ * PoolVote.mean y s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmean hτm.1) ha
    _ ≤ a * final2 Q p.2 q u h s := mul_le_mul_of_nonneg_left hpool ha
    _ ≤ p'.1 h := hlow

/-- (iv) A floor for every household along the path, when the voted pooling rate stays at least `τ0`. -/
theorem household_floor [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} {a : ℝ} {j0 : J}
    {z0 μ Rm Kt κ θ0 K0 τ0 : ℝ} (hP : Prim P j0 z0 μ Rm Kt κ θ0 K0)
    (ha : 0 ≤ a) (hγ : ∀ X h, a ≤ (P X).γ h / (1 + (P X).γ h))
    (hb : 0 < θ0 * κ / Fintype.card Hh) (hab : 1 ≤ a * (1 + μ * (θ0 * κ / Fintype.card Hh)))
    {Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ)} {ω : ℕ → Sx}
    (hstep : ∀ t, PStep P d (Pa t) (ω t) (Pa (t + 1)))
    (hpos : ∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) (hτ0 : 0 ≤ τ0)
    (hτ : ∀ t q u, Eqm (eco (P (Xc (Pa t).2))) (Pa t).1 q u →
      τ0 ≤ VotedCycle.rate (eco (P (Xc (Pa t).2))).π (fsettled2 (P (Xc (Pa t).2)) (Pa t).2 q u))
    (t : ℕ) (h : Hh) :
    a * τ0 * min (∑ k, (Pa 0).1 k) (K0 / (θ0 * κ / Fintype.card Hh)) / Fintype.card Hh ≤
      (Pa (t + 1)).1 h := by
  obtain ⟨q, u, e, hh⟩ := hh_step ha hγ (hpos t).2 (hstep t)
  have hF := self_sustaining hP ha hγ hb hab hstep hpos (t + 1)
  have hF0 : 0 ≤ min (∑ k, (Pa 0).1 k) (K0 / (θ0 * κ / Fintype.card Hh)) :=
    le_min (Finset.sum_nonneg fun k _ => ((hpos 0).1 k).le) (div_nonneg hP.hK0 hb.le)
  have hN : (0 : ℝ) < Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  refine le_trans ?_ (hh h)
  apply div_le_div_of_nonneg_right _ hN.le
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hτ t q u e) ha) hF hF0
    (mul_nonneg ha (hτ0.trans (hτ t q u e)))

end HouseholdFloor

end

#print axioms HouseholdFloor.sum_after
#print axioms HouseholdFloor.hh_step
#print axioms HouseholdFloor.household_floor
