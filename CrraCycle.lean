import CrraOverlap
import EndogenousCycle

/-! Stage 508 (draft): the recurring cycle without log utility over risk.

Household `h` has relative risk aversion `1 + δ_h` over next period's wealth, `δ_h > 0`, and values consumption now
and wealth later by `log c + γ logU`, where `logU` is the log certainty equivalent of stage 504.
Risk aversion therefore differs across households and from one, while the elasticity of
substitution between now and later is one.

(i) `joint_optimal`, `joint_unique`: consuming `y/(1+γ)` and holding the Kuhn–Tucker portfolio of size `γ y/(1+γ)`
    is the best affordable plan; consumption and state wealth of a best plan are unique.
(ii) `cstep_exists`, `cstep_pos`, `cstep_unique`: the cycle of stage 491 with these portfolios has exactly one
     next state, with positive savings.
(iii) `cpath_exists_unique`: exactly one path for each sequence of realised states.
(iv) `caccounts`, `ctotal_step`: the resource accounts and the one-period bound on total savings.

Limits: the elasticity of substitution between consumption and wealth is one, which is what makes the
saving rate constant; with a different elasticity it would depend on prices and is not treated. Later
transfers are not foreseen. `path_of` is the general path construction. -/
noncomputable section
open scoped BigOperators
open scoped Classical

namespace CrraCycle
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle

/-- Paths of a deterministic transition. -/
theorem path_of {X A : Type*} {Good : X → Prop} {St : X → A → X → Prop}
    (ex : ∀ x, Good x → ∀ a, ∃ y, St x a y) (gd : ∀ x a y, Good x → St x a y → Good y)
    (un : ∀ x a y z, Good x → St x a y → St x a z → y = z) {x0 : X} (h0 : Good x0) (ω : ℕ → A) :
    ∃ S : ℕ → X, (S 0 = x0 ∧ ∀ t, St (S t) (ω t) (S (t + 1))) ∧ (∀ t, Good (S t)) ∧
      ∀ T : ℕ → X, (T 0 = x0 ∧ ∀ t, St (T t) (ω t) (T (t + 1))) → T = S := by
  choose f hf using fun (x : {x : X // Good x}) (a : A) => ex x.1 x.2 a
  let g : ℕ → {x : X // Good x} := fun t =>
    Nat.rec ⟨x0, h0⟩ (fun n x => ⟨f x (ω n), gd x.1 (ω n) _ x.2 (hf x (ω n))⟩) t
  have hstep : ∀ t, St (g t).1 (ω t) (g (t + 1)).1 := fun t => hf (g t) (ω t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun T hT => ?_⟩
  funext t
  induction t with
  | zero => exact hT.1
  | succ n ih =>
      have h1 := hT.2 n
      rw [ih] at h1
      exact un _ _ _ _ (g n).2 h1 (hstep n)

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Value of consuming `c` and carrying the portfolio `v`. -/
def V (γ : ℝ) (π : Sx → ℝ) (δ : ℝ) (R : Sx → J → ℝ) (c : ℝ) (v : J → ℝ) : ℝ :=
  Real.log c + γ * CrraOverlap.logU π δ R v

theorem log_gap {x : ℝ} (hx : 0 < x) : 0 ≤ x - 1 - Real.log x := by
  linarith [Real.log_le_sub_one_of_pos hx]

/-- The gap to the candidate plan, from the bound on portfolios. -/
theorem key {γ y c : ℝ} (hγ : 0 < γ) (hy : 0 < y) {π : Sx → ℝ} {δ : ℝ} {R : Sx → J → ℝ}
    {q u v : J → ℝ} {g : ℝ} (hc : 0 < c)
    (h1 : γ * y / (1 + γ) * (CrraOverlap.logU π δ R v + g - CrraOverlap.logU π δ R u)
      ≤ ∑ j, q j * v j - γ * y / (1 + γ)) (hb : c + ∑ j, q j * v j ≤ y) :
    (c / (y / (1 + γ)) - 1 - Real.log (c / (y / (1 + γ)))) + γ * g
      ≤ V γ π δ R (y / (1 + γ)) u - V γ π δ R c v := by
  have hg : 0 < 1 + γ := by linarith
  have hS : 0 < γ * y / (1 + γ) := div_pos (mul_pos hγ hy) hg
  have hcs : 0 < y / (1 + γ) := div_pos hy hg
  have h2 : CrraOverlap.logU π δ R v + g - CrraOverlap.logU π δ R u
      ≤ (∑ j, q j * v j) / (γ * y / (1 + γ)) - 1 := by
    rw [div_sub_one hS.ne', le_div_iff₀ hS]
    exact (mul_comm _ _).trans_le h1
  have hbud : c / (y / (1 + γ)) + γ * ((∑ j, q j * v j) / (γ * y / (1 + γ))) ≤ 1 + γ := by
    have e : c / (y / (1 + γ)) + γ * ((∑ j, q j * v j) / (γ * y / (1 + γ)))
        = (1 + γ) * ((c + ∑ j, q j * v j) / y) := by
      field_simp
    rw [e]
    have : (c + ∑ j, q j * v j) / y ≤ 1 := (div_le_one hy).2 hb
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hγ.le
  rw [Real.log_div hc.ne' hcs.ne']
  unfold V
  nlinarith

/-- (i) The candidate plan is optimal. -/
theorem joint_optimal {γ y c : ℝ} (hγ : 0 < γ) (hy : 0 < y) {π : Sx → ℝ} (hπ : ∀ s, 0 < π s)
    (hπ1 : ∑ s, π s = 1) {δ : ℝ} (hδ : 0 < δ) {R : Sx → J → ℝ} {q u v : J → ℝ}
    (hk : CrraOverlap.Kkt π δ R (γ * y / (1 + γ)) q u) (hc : 0 < c) (hv : ∀ j, 0 ≤ v j)
    (hWv : ∀ s, 0 < W R v s) (hb : c + ∑ j, q j * v j ≤ y) :
    V γ π δ R c v ≤ V γ π δ R (y / (1 + γ)) u := by
  have hg : 0 < 1 + γ := by linarith
  have h := key hγ hy hc (CrraOverlap.kkt_gap hπ hπ1 hδ (div_pos (mul_pos hγ hy) hg) hk hv hWv) hb
  have h1 : 0 ≤ c / (y / (1 + γ)) - 1 - Real.log (c / (y / (1 + γ))) :=
    log_gap (div_pos hc (div_pos hy hg))
  have h2 : 0 ≤ CrraOverlap.gap π δ R u v :=
    Finset.sum_nonneg fun s _ => CrraOverlap.gap_term_nonneg hπ hπ1 δ hk.wpos hWv s
  linarith [mul_nonneg hγ.le h2]

/-- (i) A plan that does as well has the same consumption and state wealth. -/
theorem joint_unique {γ y c : ℝ} (hγ : 0 < γ) (hy : 0 < y) {π : Sx → ℝ} (hπ : ∀ s, 0 < π s)
    (hπ1 : ∑ s, π s = 1) {δ : ℝ} (hδ : 0 < δ) {R : Sx → J → ℝ} {q u v : J → ℝ}
    (hk : CrraOverlap.Kkt π δ R (γ * y / (1 + γ)) q u) (hc : 0 < c) (hv : ∀ j, 0 ≤ v j)
    (hWv : ∀ s, 0 < W R v s) (hb : c + ∑ j, q j * v j ≤ y)
    (hge : V γ π δ R (y / (1 + γ)) u ≤ V γ π δ R c v) :
    c = y / (1 + γ) ∧ ∀ s, W R v s = W R u s := by
  have hg : 0 < 1 + γ := by linarith
  have hcs : 0 < y / (1 + γ) := div_pos hy hg
  have h := key hγ hy hc (CrraOverlap.kkt_gap hπ hπ1 hδ (div_pos (mul_pos hγ hy) hg) hk hv hWv) hb
  have h1 : 0 ≤ c / (y / (1 + γ)) - 1 - Real.log (c / (y / (1 + γ))) := log_gap (div_pos hc hcs)
  have ht : ∀ s ∈ Finset.univ, 0 ≤ π s * CrraOverlap.pw δ (W R u s) / CrraOverlap.G π δ R u
      * (W R v s / W R u s - 1 - Real.log (W R v s / W R u s)) := fun s _ =>
    CrraOverlap.gap_term_nonneg hπ hπ1 δ hk.wpos hWv s
  have h2 : 0 ≤ CrraOverlap.gap π δ R u v := Finset.sum_nonneg ht
  have h3 := mul_nonneg hγ.le h2
  constructor
  · by_contra hne
    have hne' : c / (y / (1 + γ)) ≠ 1 := fun h0 => hne ((div_eq_one_iff_eq hcs.ne').1 h0)
    linarith [Real.log_lt_sub_one_of_pos (div_pos hc hcs) hne']
  · intro s
    have hz : CrraOverlap.gap π δ R u v = 0 := by
      have : γ * CrraOverlap.gap π δ R u v = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hγ.ne'
    have hs := (Finset.sum_eq_zero_iff_of_nonneg ht).1 hz s (Finset.mem_univ s)
    have hw : π s * CrraOverlap.pw δ (W R u s) / CrraOverlap.G π δ R u ≠ 0 :=
      (div_pos (mul_pos (hπ s) (Real.exp_pos _)) (CrraOverlap.G_pos hπ hπ1 δ R u)).ne'
    have h4 := (mul_eq_zero.1 hs).resolve_left hw
    by_contra hne
    have hne' : W R v s / W R u s ≠ 1 := fun h0 => hne ((div_eq_one_iff_eq (hk.wpos s).ne').1 h0)
    linarith [Real.log_lt_sub_one_of_pos (div_pos (hWv s) (hk.wpos s)) hne']

/-- One period. -/
def CStep (E : Economy Sx J Hh) (δ : Hh → ℝ) (S : Hh → ℝ) (s : Sx) (S' : Hh → ℝ) : Prop :=
  ∃ q u, CrraOverlap.CEq E.θ E.K E.c E.π δ E.R S q u ∧ ∀ h, S' h = next E q u s h

section general
variable {E : Economy Sx J Hh} {δ : Hh → ℝ} {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}

theorem csurplus_nonneg (e : CrraOverlap.CEq E.θ E.K E.c E.π δ E.R S q u) : 0 ≤ surplus E q u := by
  refine Finset.sum_nonneg fun j _ => ?_
  have h := supplyC_optimal (c := E.c j) (q := q j) (E.hθ j) (E.hK j) le_rfl (E.hK j).le
  rw [← e.clears j] at h
  unfold realCost
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, sub_zero] at h
  exact h

theorem cincome_pos (e : CrraOverlap.CEq E.θ E.K E.c E.π δ E.R S q u) (s : Sx) (h : Hh) :
    0 < income E q u s h :=
  add_pos_of_pos_of_nonneg ((e.kkt h).wpos s) (mul_nonneg (E.hς h) (csurplus_nonneg e))

theorem cnext_pos [Nonempty Hh] (e : CrraOverlap.CEq E.θ E.K E.c E.π δ E.R S q u) (s : Sx) (h : Hh) :
    0 < next E q u s h := by
  have hN : (0 : ℝ) < Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  have hy := cincome_pos e s h
  have ha : 0 < (∑ k, income E q u s k) / (Fintype.card Hh : ℝ) :=
    div_pos (Finset.sum_pos (fun k _ => cincome_pos e s k) Finset.univ_nonempty) hN
  refine mul_pos (E.hβ h) ?_
  rcases eq_or_lt_of_le E.hτ1 with h1 | h1
  · rw [h1]; simpa using ha
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h1) hy) (mul_nonneg E.hτ0 ha.le)

/-- (ii) Savings stay positive. -/
theorem cstep_pos [Nonempty Hh] {S' : Hh → ℝ} {s : Sx} (h : CStep E δ S s S') (k : Hh) :
    0 < S' k := by
  obtain ⟨q, u, e, hn⟩ := h
  rw [hn]; exact cnext_pos e s k

/-- The next state depends only on state wealth, capacities and prices of financed projects. -/
theorem next_congr {q' : J → ℝ} {u' : Hh → J → ℝ}
    (e : CrraOverlap.CEq E.θ E.K E.c E.π δ E.R S q u)
    (hu : (∀ h s, W E.R (u h) s = W E.R (u' h) s) ∧ (∀ j, ∑ h, u h j = ∑ h, u' h j) ∧
      ∀ j, 0 < ∑ h, u h j → q j = q' j) (s : Sx) (h : Hh) :
    next E q u s h = next E q' u' s h := by
  obtain ⟨hW, hX, hq⟩ := hu
  have hsur : surplus E q u = surplus E q' u' := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold realCost
    rw [← hX j]
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun h (_ : h ∈ Finset.univ) =>
      (e.kkt h).nonneg j) with h0 | h0
    · rw [← h0]; ring
    · rw [hq j h0]
  have hinc : ∀ h, income E q u s h = income E q' u' s h := fun h => by
    unfold income; rw [hW h s, hsur]
  unfold next
  simp only [hinc]

/-- Issue proceeds equal the savings spent. -/
theorem cspending (e : CrraOverlap.CEq E.θ E.K E.c E.π δ E.R S q u) :
    ∑ j, q j * (∑ h, u h j) = ∑ h, S h := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ => (e.kkt h).budget

/-- (iv) Resource accounts. -/
theorem caccounts (e : CrraOverlap.CEq E.θ E.K E.c E.π δ E.R S q u) (s : Sx) :
    ∑ h, income E q u s h + ∑ j, realCost E u j
      = ∑ j, E.R s j * (∑ h, u h j) + ∑ h, S h := by
  rw [income_sum, ← cspending e]
  unfold surplus
  rw [Finset.sum_sub_distrib]
  ring

/-- (iv) One-period bound on total savings. -/
theorem ctotal_step [Nonempty Hh] {M : ℝ} (hM : ∀ s, ∑ j, E.R s j * E.K j ≤ M) {S' : Hh → ℝ}
    {s : Sx} (h : CStep E δ S s S') : ∑ h, S' h ≤ E.b * (M + ∑ h, S h) := by
  obtain ⟨q, u, e, hn⟩ := h
  simp only [hn]
  have ha : 0 ≤ (∑ k, income E q u s k) / (Fintype.card Hh : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun k _ => (cincome_pos e s k).le) (Nat.cast_nonneg _)
  have h0 : ∑ h, next E q u s h ≤ E.b * ∑ h, income E q u s h := by
    rw [← pool_conserves E q u s, Finset.mul_sum]
    exact Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (E.hβb h)
      (add_nonneg (mul_nonneg (sub_nonneg.2 E.hτ1) (cincome_pos e s h).le)
        (mul_nonneg E.hτ0 ha))
  refine le_trans h0 (mul_le_mul_of_nonneg_left ?_ (b_pos E).le)
  have h1 := caccounts e s
  have h2 : ∑ j, E.R s j * (∑ h, u h j) ≤ ∑ j, E.R s j * E.K j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by rw [e.clears j]; exact min_le_right _ _) (E.hR s j)
  have h3 : 0 ≤ ∑ j, realCost E u j := Finset.sum_nonneg fun j _ => by
    have h4 : 0 ≤ ∑ h, u h j := Finset.sum_nonneg fun h _ => (e.kkt h).nonneg j
    exact add_nonneg (mul_nonneg (E.hc j) h4)
      (div_nonneg (sq_nonneg _) (by have := E.hθ j; linarith))
  linarith [hM s]

end general

/-- (ii) A next state exists. -/
theorem cstep_exists [Nonempty Hh] (E : Economy Sx J Hh) {δ : Hh → ℝ} (hδ : ∀ h, 0 < δ h)
    {S : Hh → ℝ} (hS : ∀ h, 0 < S h) (s : Sx) : ∃ S', CStep E δ S s S' := by
  obtain ⟨q, u, e⟩ :=
    CrraOverlap.crra_exists E.hθ E.hc E.hK hS E.hπ E.hπ1 hδ E.hR E.hcov E.hpay
  exact ⟨_, q, u, e, fun _ => rfl⟩

/-- (ii) The next state is unique. -/
theorem cstep_unique (E : Economy Sx J Hh) {δ : Hh → ℝ} (hδ : ∀ h, 0 < δ h) {S : Hh → ℝ}
    (hS : ∀ h, 0 < S h) {s : Sx} {S1 S2 : Hh → ℝ} (h1 : CStep E δ S s S1)
    (h2 : CStep E δ S s S2) : S1 = S2 := by
  obtain ⟨q, u, e, hn⟩ := h1
  obtain ⟨q', u', e', hn'⟩ := h2
  funext h
  rw [hn h, hn' h]
  exact next_congr e (CrraOverlap.crra_unique E.hθ hS E.hπ E.hπ1 hδ e e') s h

/-- (iii) Exactly one path. -/
theorem cpath_exists_unique [Nonempty Hh] (E : Economy Sx J Hh) {δ : Hh → ℝ}
    (hδ : ∀ h, 0 < δ h) {S0 : Hh → ℝ} (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, CStep E δ (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, CStep E δ (T t) (ω t) (T (t + 1))) → T = S :=
  path_of (Good := fun S : Hh → ℝ => ∀ h, 0 < S h) (fun _ hS s => cstep_exists E hδ hS s)
    (fun _ _ _ _ h => cstep_pos h) (fun _ _ _ _ hS h1 h2 => cstep_unique E hδ hS h1 h2) hS0 ω

end CrraCycle

end

#print axioms CrraCycle.path_of
#print axioms CrraCycle.joint_optimal
#print axioms CrraCycle.joint_unique
#print axioms CrraCycle.cstep_exists
#print axioms CrraCycle.cstep_pos
#print axioms CrraCycle.cstep_unique
#print axioms CrraCycle.cpath_exists_unique
#print axioms CrraCycle.caccounts
#print axioms CrraCycle.ctotal_step
