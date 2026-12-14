import HouseholdFloor
import CostlyGrowth

/-! Stage 781 (draft): a household savings floor with no condition on the voted pooling rate (688's open case).

778 (`HouseholdFloor`) gives each household a floor when every voted pooling rate is at least `τ0 > 0`. Its note
leaves open the case with no lower bound on the rate. Here the founders' surplus does the work that pooling did in
778, for every household with a share of it.

(i)   `after_ge_own`: pooling at any rate in `[0, 1]` leaves a household at least `1/N` of its own resources.
(ii)  `surplus_floor`: if start-up costs are at most `cm > 0` and the supply slopes `θ_j` at most `θm`, founders'
      surplus is at least `σ(A) = min (A/(4n)) ((A/n)² / (8 cm² θm))`, where `A` is total savings and `n` the number of
      issues.
(iii) `share_step`: in one period, a household whose surplus share is at least `ς0` saves at least
      `a · η · ς0 · σ(A) / N`, where `a` bounds saving propensities and `η ≤ 1 − τ_C` bounds the share kept by the
      claims pool. No bound on the voted pooling rate is used.
(iv)  `share_floor`: along a path whose total savings stay at least `F ≥ 0`, the household's savings from period 1 on
      are at least `a · η · ς0 · σ(F) / N`.
(v)   `share_floor_prim`: under 688's hypotheses the aggregate floor `F` is 688's, so the household floor holds from
      the primitives.

Not claimed: a floor for a household with no surplus share, no claims share and no pooling. Its savings follow its own
portfolio return, which nothing here bounds below one, so that case stays OPEN (no counterexample is built).
`θm` is needed: with very elastic supply, price is close to cost and surplus is close to zero.
Status: draft. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace ShareFloor
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle ControlCycle ClaimsCycle FullCycle
  InstalledCapital JointLoop PooledLoop SelfSustaining IncomeFloor CostlyGrowth

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- The surplus floor as a function of total savings. -/
def sig (n cm θm A : ℝ) : ℝ := min (A / n / 4) ((A / n) ^ 2 / (8 * cm ^ 2 * θm))

omit [Fintype Sx] in
/-- (i) Pooling at any rate keeps at least `1/N` of own resources. -/
theorem after_ge_own [Nonempty Hh] {y : Hh → Sx → ℝ} (hy : ∀ k t, 0 < y k t) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (h : Hh) (s : Sx) :
    y h s / Fintype.card Hh ≤ PoolVote.after (y h) (PoolVote.mean y) τ s := by
  have hN : (1 : ℝ) ≤ Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  have hm : y h s / Fintype.card Hh ≤ PoolVote.mean y s := by
    unfold PoolVote.mean
    exact div_le_div_of_nonneg_right
      (Finset.single_le_sum (f := fun k => y k s) (fun k _ => (hy k s).le) (Finset.mem_univ h)) (by linarith)
  have hyN : y h s / Fintype.card Hh ≤ y h s := div_le_self (hy h s).le hN
  unfold PoolVote.after
  have a1 := mul_le_mul_of_nonneg_left hyN (sub_nonneg.2 hτ1)
  have a2 := mul_le_mul_of_nonneg_left hm hτ0
  nlinarith

/-- One issue's share of the surplus. -/
theorem part_lower {E : Economy Sx J Hh} {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ} (e : Eqm E S q u) (j : J) :
    (q j * (∑ h, u h j) - E.c j * (∑ h, u h j)) / 2 ≤ q j * (∑ h, u h j) - realCost E u j ∧
      (∑ h, u h j) ^ 2 / (2 * E.θ j) ≤ q j * (∑ h, u h j) - realCost E u j := by
  have hc := cap_le e j
  have hθ := E.hθ j
  set X := ∑ h, u h j
  have h1 : X ^ 2 / (2 * E.θ j) ≤ (q j - E.c j) * X / 2 := by
    rw [div_le_div_iff₀ (by linarith) two_pos]; nlinarith
  unfold realCost
  constructor
  · have e1 : (q j * X - E.c j * X) / 2 = (q j - E.c j) * X / 2 := by ring
    rw [e1]; linarith
  · linarith

/-- Total savings are nonnegative in equilibrium. -/
theorem sav_nonneg {E : Economy Sx J Hh} {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ} (e : Eqm E S q u) :
    0 ≤ ∑ h, S h := by
  rw [← spending E e]
  exact Finset.sum_nonneg fun k _ => by
    have h1 := (part_lower e k).2
    have h2 : 0 ≤ (∑ h, u h k) ^ 2 / (2 * E.θ k) := div_nonneg (sq_nonneg _) (by linarith [E.hθ k])
    have h3 : 0 ≤ realCost E u k :=
      add_nonneg (mul_nonneg (E.hc k) (cap_nonneg e k)) (div_nonneg (sq_nonneg _) (by linarith [E.hθ k]))
    linarith

/-- (ii) A floor on founders' surplus. -/
theorem surplus_floor {E : Economy Sx J Hh} {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ} (e : Eqm E S q u)
    {cm θm : ℝ} (hcm : 0 < cm) (hθm : 0 < θm) (hc : ∀ j, E.c j ≤ cm) (hθ : ∀ j, E.θ j ≤ θm) :
    sig (Fintype.card J) cm θm (∑ h, S h) ≤ surplus E q u := by
  have hpart : ∀ j, 0 ≤ q j * (∑ h, u h j) - realCost E u j := fun j =>
    le_trans (div_nonneg (sq_nonneg _) (by linarith [E.hθ j])) (part_lower e j).2
  rcases isEmpty_or_nonempty J with hJ | hJ
  · have h0 : (Fintype.card J : ℝ) = 0 := by simp
    unfold sig; rw [h0]; simp only [div_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, min_self]
    exact surplus_nonneg E e
  obtain ⟨j, hj⟩ := Finite.exists_max (fun k => q k * ∑ h, u h k)
  set n : ℝ := ((Fintype.card J : ℕ) : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set A := ∑ h, S h with hA
  set X := ∑ h, u h j with hX
  set s := q j * X with hs
  have hX0 : 0 ≤ X := cap_nonneg e j
  have hA0 : 0 ≤ A := sav_nonneg e
  have hsA : A / n ≤ s := by
    rw [div_le_iff₀ hn0, hA, ← spending E e]
    calc ∑ k, q k * ∑ h, u h k ≤ ∑ _k : J, s := Finset.sum_le_sum fun k _ => hj k
      _ = s * n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]; ring
  have hsingle : q j * X - realCost E u j ≤ surplus E q u :=
    Finset.single_le_sum (f := fun k => q k * (∑ h, u h k) - realCost E u k) (fun k _ => hpart k)
      (Finset.mem_univ j)
  obtain ⟨p1, p2⟩ := part_lower e j
  have hθj := E.hθ j
  rcases le_or_gt (E.c j * X) (s / 2) with hcase | hcase
  · have : A / n / 4 ≤ q j * X - realCost E u j := by
      have : (s - E.c j * X) / 2 ≤ q j * X - realCost E u j := p1
      linarith
    exact (min_le_left _ _).trans (this.trans hsingle)
  · have hXl : A / n / (2 * cm) ≤ X := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_right (hc j) hX0
      linarith
    have hAn : 0 ≤ A / n / (2 * cm) := div_nonneg (div_nonneg hA0 hn0.le) (by linarith)
    have hsq : (A / n / (2 * cm)) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hAn hXl 2
    have hθX : X ^ 2 / (2 * θm) ≤ X ^ 2 / (2 * E.θ j) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith [hθ j])
    have e1 : (A / n) ^ 2 / (8 * cm ^ 2 * θm) = (A / n / (2 * cm)) ^ 2 / (2 * θm) := by
      field_simp; ring
    have h3 : (A / n) ^ 2 / (8 * cm ^ 2 * θm) ≤ X ^ 2 / (2 * θm) := by
      rw [e1]; exact div_le_div_of_nonneg_right hsq (by linarith)
    exact (min_le_right _ _).trans (h3.trans (hθX.trans (p2.trans hsingle)))

theorem sig_nonneg {n cm θm A : ℝ} (hn : 0 ≤ n) (hcm : 0 < cm) (hθm : 0 < θm) (hA : 0 ≤ A) :
    0 ≤ sig n cm θm A :=
  le_min (by positivity) (by positivity)

theorem sig_mono {n cm θm A B : ℝ} (hn : 0 ≤ n) (hcm : 0 < cm) (hθm : 0 < θm) (hA : 0 ≤ A) (hAB : A ≤ B) :
    sig n cm θm A ≤ sig n cm θm B := by
  unfold sig
  have h1 : A / n ≤ B / n := div_le_div_of_nonneg_right hAB hn
  have h0 : 0 ≤ A / n := div_nonneg hA hn
  refine min_le_min (by linarith) (div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by positivity))

/-- (iii) One period: a floor for each household with a surplus share, whatever the voted pooling rate. -/
theorem share_step [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hγ : ∀ X h, a ≤ (P X).γ h / (1 + (P X).γ h)) {cm θm η ς0 : ℝ} (hcm : 0 < cm) (hθm : 0 < θm)
    (hc : ∀ X j, (eco (P X)).c j ≤ cm) (hθ : ∀ X j, (eco (P X)).θ j ≤ θm)
    (hη0 : 0 ≤ η) (hη : ∀ X, η ≤ 1 - (P X).C.τ) (hς0 : 0 ≤ ς0) {h : Hh} (hς : ∀ X, ς0 ≤ (eco (P X)).ς h)
    {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx} (hH : ∀ h j, 0 ≤ p.2 h j) (hs : PStep P d p s p') :
    a * η * ς0 * sig (Fintype.card J) cm θm (∑ k, p.1 k) / Fintype.card Hh ≤ p'.1 h := by
  obtain ⟨q, u, e, hS, _⟩ := hs
  set Q := P (Xc p.2) with hQ
  have hN : (0 : ℝ) < Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  set y := fsettled2 Q p.2 q u with hy
  have hypos : ∀ k t, 0 < y k t := fun k t => fsettled2_pos e hH k t
  have hτm := (VotedCycle.rate_undefeated (fun k t => ((eco Q).hπ k t).le) hypos).1
  -- savings at least `a` times resources after the pools
  have hlow : a * final2 Q p.2 q u h s ≤ p'.1 h := by
    rw [hS h, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (hγ _ h) (final2_pos e hH h s).le
  -- the income pool keeps `1/N` of own resources
  have hpool : y h s / Fintype.card Hh ≤ final2 Q p.2 q u h s :=
    after_ge_own hypos hτm.1 hτm.2 h s
  -- the claims pool keeps `1 − τ_C` of income
  have hset : (1 - Q.C.τ) * finc2 Q p.2 q u h s ≤ y h s := by
    rw [hy]
    have hP := ffund2_nonneg e hH s
    have h2 : 0 ≤ frac (ffund2 Q p.2 q u s) (∑ k, fallowed2 Q p.2 q u k s) * fallowed2 Q p.2 q u h s :=
      mul_nonneg (frac_nonneg hP) (fallowed2_nonneg e hH h s)
    have h3 : 0 ≤ (ffund2 Q p.2 q u s - frac (ffund2 Q p.2 q u s) (∑ k, fallowed2 Q p.2 q u k s)
          * ∑ k, fallowed2 Q p.2 q u k s) / (Fintype.card Hh : ℝ) :=
      div_nonneg (sub_nonneg.2 (pay_le_pool hP)) (Nat.cast_nonneg _)
    unfold fsettled2
    linarith
  -- income includes the surplus share
  have hcinc : (eco Q).ς h * surplus (eco Q) q u ≤ cinc (eco Q) (altNet Q) Q.C.z q u h s := by
    have := mul_pos (Q.C.hz h s) (tilt_wealth_pos (eco Q).hR (altNet_nonneg Q) (altNet_pos Q)
      (control_mem (eco Q) (altNet Q) Q.C.z q u) (e.kelly h).nonneg ((e.kelly h).wpos s))
    unfold cinc; linarith
  have hfinc := cinc_le_finc2 e hH h s
  have hsur := surplus_floor e hcm hθm (hc _) (hθ _)
  have hsig0 : 0 ≤ sig (Fintype.card J) cm θm (∑ k, p.1 k) :=
    sig_nonneg (Nat.cast_nonneg _) hcm hθm (sav_nonneg e)
  have hsur0 : 0 ≤ surplus (eco Q) q u := surplus_nonneg (eco Q) e
  have hςh := hς (Xc p.2)
  have k1 : ς0 * sig (Fintype.card J) cm θm (∑ k, p.1 k) ≤ (eco Q).ς h * surplus (eco Q) q u :=
    mul_le_mul hςh hsur hsig0 (hς0.trans hςh)
  have hc0 : 0 ≤ cinc (eco Q) (altNet Q) Q.C.z q u h s :=
    (mul_nonneg (hς0.trans hςh) hsur0).trans hcinc
  have hηQ := hη (Xc p.2)
  have k2 : η * cinc (eco Q) (altNet Q) Q.C.z q u h s ≤ (1 - Q.C.τ) * finc2 Q p.2 q u h s :=
    mul_le_mul hηQ hfinc hc0 (hη0.trans hηQ)
  have k3 : η * (ς0 * sig (Fintype.card J) cm θm (∑ k, p.1 k)) ≤ y h s :=
    (mul_le_mul_of_nonneg_left (k1.trans hcinc) hη0).trans (k2.trans hset)
  have k4 : η * (ς0 * sig (Fintype.card J) cm θm (∑ k, p.1 k)) / Fintype.card Hh
      ≤ final2 Q p.2 q u h s :=
    (div_le_div_of_nonneg_right k3 hN.le).trans hpool
  have k5 := mul_le_mul_of_nonneg_left k4 ha
  have e1 : a * η * ς0 * sig (Fintype.card J) cm θm (∑ k, p.1 k) / Fintype.card Hh
      = a * (η * (ς0 * sig (Fintype.card J) cm θm (∑ k, p.1 k)) / Fintype.card Hh) := by ring
  rw [e1]; exact k5.trans hlow

/-- (iv) Along a path whose total savings stay at least `F`, a floor for the household from period 1 on. -/
theorem share_floor [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hγ : ∀ X h, a ≤ (P X).γ h / (1 + (P X).γ h)) {cm θm η ς0 F : ℝ} (hcm : 0 < cm) (hθm : 0 < θm)
    (hc : ∀ X j, (eco (P X)).c j ≤ cm) (hθ : ∀ X j, (eco (P X)).θ j ≤ θm)
    (hη0 : 0 ≤ η) (hη : ∀ X, η ≤ 1 - (P X).C.τ) (hς0 : 0 ≤ ς0) {h : Hh} (hς : ∀ X, ς0 ≤ (eco (P X)).ς h)
    (hF : 0 ≤ F) {Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ)} {ω : ℕ → Sx}
    (hstep : ∀ t, PStep P d (Pa t) (ω t) (Pa (t + 1))) (hH : ∀ t h j, 0 ≤ (Pa t).2 h j)
    (hagg : ∀ t, F ≤ ∑ k, (Pa t).1 k) (t : ℕ) :
    a * η * ς0 * sig (Fintype.card J) cm θm F / Fintype.card Hh ≤ (Pa (t + 1)).1 h := by
  have hN : (0 : ℝ) ≤ Fintype.card Hh := Nat.cast_nonneg _
  have hm := sig_mono (Nat.cast_nonneg (Fintype.card J)) hcm hθm hF (hagg t)
  have h1 : a * η * ς0 * sig (Fintype.card J) cm θm F ≤
      a * η * ς0 * sig (Fintype.card J) cm θm (∑ k, (Pa t).1 k) :=
    mul_le_mul_of_nonneg_left hm (mul_nonneg (mul_nonneg ha hη0) hς0)
  exact (div_le_div_of_nonneg_right h1 hN).trans
    (share_step ha hγ hcm hθm hc hθ hη0 hη hς0 hς (hH t) (hstep t))

/-- (v) With 688's primitives, the aggregate floor is 688's, so the household floor holds from primitives. -/
theorem share_floor_prim [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} {a : ℝ} {j0 : J}
    {z0 μ Rm Kt κ θ0 K0 : ℝ} (hP : Prim P j0 z0 μ Rm Kt κ θ0 K0)
    (ha : 0 ≤ a) (hγ : ∀ X h, a ≤ (P X).γ h / (1 + (P X).γ h))
    (hb : 0 < θ0 * κ / Fintype.card Hh) (hab : 1 ≤ a * (1 + μ * (θ0 * κ / Fintype.card Hh)))
    {cm θm η ς0 : ℝ} (hcm : 0 < cm) (hθm : 0 < θm)
    (hc : ∀ X j, (eco (P X)).c j ≤ cm) (hθ : ∀ X j, (eco (P X)).θ j ≤ θm)
    (hη0 : 0 ≤ η) (hη : ∀ X, η ≤ 1 - (P X).C.τ) (hς0 : 0 ≤ ς0) {h : Hh} (hς : ∀ X, ς0 ≤ (eco (P X)).ς h)
    {Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ)} {ω : ℕ → Sx}
    (hstep : ∀ t, PStep P d (Pa t) (ω t) (Pa (t + 1)))
    (hpos : ∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) (t : ℕ) :
    a * η * ς0 * sig (Fintype.card J) cm θm
        (min (∑ k, (Pa 0).1 k) (K0 / (θ0 * κ / Fintype.card Hh))) / Fintype.card Hh
      ≤ (Pa (t + 1)).1 h :=
  share_floor ha hγ hcm hθm hc hθ hη0 hη hς0 hς
    (le_min (Finset.sum_nonneg fun k _ => ((hpos 0).1 k).le) (div_nonneg hP.hK0 hb.le))
    hstep (fun t => (hpos t).2) (fun t => self_sustaining hP ha hγ hb hab hstep hpos t) t

theorem floor_pos {a η ς0 n cm θm F : ℝ} {N : ℝ} (ha : 0 < a) (hη : 0 < η) (hς : 0 < ς0) (hn : 0 < n)
    (hcm : 0 < cm) (hθm : 0 < θm) (hF : 0 < F) (hN : 0 < N) : 0 < a * η * ς0 * sig n cm θm F / N := by
  unfold sig
  have : 0 < min (F / n / 4) ((F / n) ^ 2 / (8 * cm ^ 2 * θm)) := lt_min (by positivity) (by positivity)
  positivity

#print axioms ShareFloor.after_ge_own
#print axioms ShareFloor.surplus_floor
#print axioms ShareFloor.share_step
#print axioms ShareFloor.share_floor
#print axioms ShareFloor.share_floor_prim
#print axioms ShareFloor.floor_pos

end ShareFloor

end
