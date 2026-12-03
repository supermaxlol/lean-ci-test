import OverlapHeteroExistence

/-! Stage 491 (draft): a recurring ownership economy whose investment is determined inside it.

Each period starts with household savings `S_h > 0`. The stage-490 equilibrium then fixes, jointly,
which projects are financed, the capacity of each, the issue prices and who owns what. A state `s`
is realised. Household `h` receives the state payoff of its holdings plus a share `ς_h` of the
founders' surplus (issue proceeds less real cost, carried over). A pooling rule sends the fraction
`τ` of every income to a mutual pool that is divided equally; household `h` saves the fraction `β_h`
of the result, and that is next period's `S_h`.

(i) `step_exists`, `step_unique`: from positive savings a next state exists, is positive, and does
    not depend on which equilibrium is selected.
(ii) `path_exists_unique`: for every sequence of realised states there is exactly one path of
     savings, all positive.
(iii) `accounts`: total income plus real cost equals total output plus total savings spent.
(iv) `total_step`, `total_bounded`: `Σ S' ≤ b (M + Σ S)`, so with `b < 1` totals stay bounded, where `M` bounds
     output at full capacity and `b` bounds the saving rates.
(v) `share_floor`: with pooling, every household's share of next savings is at least
    `β_h τ / (N b)` whatever state is realised.
(vi) `expansion_threshold`: with two projects of equal payoffs, one costless to start and one with
     start-up marginal cost `c`, the second is financed exactly when total savings exceed `θ c²`.
     Reinvested income therefore decides which projects are financed next.

Given from outside: the project list, payoffs per unit, beliefs, the saving rates, the pooling
rate and the sequence of realised states. Saving rates and the pooling rate are rules, not
household choices, and no claim is made that totals grow. Effort, voting and claim disputes are
not part of this stage. -/
noncomputable section
open scoped BigOperators
open scoped Classical

namespace EndogenousCycle
open OverlapUniqueness OverlapHeteroExistence

/-- Primitives. -/
structure Economy (Sx J Hh : Type*) [Fintype Sx] [Fintype J] [Fintype Hh] where
  θ : J → ℝ
  K : J → ℝ
  c : J → ℝ
  R : Sx → J → ℝ
  π : Hh → Sx → ℝ
  ς : Hh → ℝ
  β : Hh → ℝ
  τ : ℝ
  b : ℝ
  hθ : ∀ j, 0 < θ j
  hK : ∀ j, 0 < K j
  hc : ∀ j, 0 ≤ c j
  hR : ∀ s j, 0 ≤ R s j
  hcov : ∀ s, ∃ j, 0 < R s j
  hpay : ∀ j, ∃ s, 0 < R s j
  hπ : ∀ h s, 0 < π h s
  hπ1 : ∀ h, ∑ s, π h s = 1
  hς : ∀ h, 0 ≤ ς h
  hς1 : ∑ h, ς h = 1
  hβ : ∀ h, 0 < β h
  hβb : ∀ h, β h ≤ b
  hτ0 : 0 ≤ τ
  hτ1 : τ ≤ 1

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- The period equilibrium: projects financed, capacities, prices and ownership. -/
abbrev Eqm (E : Economy Sx J Hh) (S : Hh → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) : Prop :=
  SelEq E.θ E.K E.c E.π E.R S q u

/-- Real cost of capacity in project `j`. -/
def realCost (E : Economy Sx J Hh) (u : Hh → J → ℝ) (j : J) : ℝ :=
  E.c j * (∑ h, u h j) + (∑ h, u h j) ^ 2 / (2 * E.θ j)

/-- Founders' surplus. -/
def surplus (E : Economy Sx J Hh) (q : J → ℝ) (u : Hh → J → ℝ) : ℝ :=
  ∑ j, (q j * (∑ h, u h j) - realCost E u j)

/-- Income in state `s`. -/
def income (E : Economy Sx J Hh) (q : J → ℝ) (u : Hh → J → ℝ) (s : Sx) (h : Hh) : ℝ :=
  W E.R (u h) s + E.ς h * surplus E q u

/-- Next period's savings after pooling. -/
def next (E : Economy Sx J Hh) (q : J → ℝ) (u : Hh → J → ℝ) (s : Sx) (h : Hh) : ℝ :=
  E.β h * ((1 - E.τ) * income E q u s h
    + E.τ * ((∑ k, income E q u s k) / Fintype.card Hh))

/-- One period. -/
def Step (E : Economy Sx J Hh) (S : Hh → ℝ) (s : Sx) (S' : Hh → ℝ) : Prop :=
  ∃ q u, Eqm E S q u ∧ ∀ h, S' h = next E q u s h

theorem surplus_nonneg (E : Economy Sx J Hh) {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : Eqm E S q u) : 0 ≤ surplus E q u := by
  refine Finset.sum_nonneg fun j _ => ?_
  have h := supplyC_optimal (c := E.c j) (q := q j) (E.hθ j) (E.hK j) le_rfl (E.hK j).le
  rw [← e.clears j] at h
  unfold realCost
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, sub_zero] at h
  exact h

theorem income_pos (E : Economy Sx J Hh) {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : Eqm E S q u) (s : Sx) (h : Hh) : 0 < income E q u s h :=
  add_pos_of_pos_of_nonneg ((e.kelly h).wpos s) (mul_nonneg (E.hς h) (surplus_nonneg E e))

theorem next_pos [Nonempty Hh] (E : Economy Sx J Hh) {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : Eqm E S q u) (s : Sx) (h : Hh) : 0 < next E q u s h := by
  have hN : (0 : ℝ) < Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  have hy := income_pos E e s h
  have ha : 0 < (∑ k, income E q u s k) / (Fintype.card Hh : ℝ) :=
    div_pos (Finset.sum_pos (fun k _ => income_pos E e s k) Finset.univ_nonempty) hN
  refine mul_pos (E.hβ h) ?_
  rcases eq_or_lt_of_le E.hτ1 with h1 | h1
  · rw [h1]; simpa using ha
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h1) hy) (mul_nonneg E.hτ0 ha.le)

/-- (i) A next state exists and is positive. -/
theorem step_exists [Nonempty Hh] (E : Economy Sx J Hh) {S : Hh → ℝ} (hS : ∀ h, 0 < S h)
    (s : Sx) : ∃ S', Step E S s S' := by
  obtain ⟨q, u, e⟩ := sel_exists E.hθ E.hc E.hK hS E.hπ E.hπ1 E.hR E.hcov E.hpay
  exact ⟨_, q, u, e, fun _ => rfl⟩

theorem step_pos [Nonempty Hh] (E : Economy Sx J Hh) {S S' : Hh → ℝ} {s : Sx}
    (h : Step E S s S') (k : Hh) : 0 < S' k := by
  obtain ⟨q, u, e, hn⟩ := h
  rw [hn]; exact next_pos E e s k

/-- (i) The next state does not depend on the equilibrium selected. -/
theorem step_unique (E : Economy Sx J Hh) {S : Hh → ℝ} (hS : ∀ h, 0 < S h) {s : Sx}
    {S1 S2 : Hh → ℝ} (h1 : Step E S s S1) (h2 : Step E S s S2) : S1 = S2 := by
  obtain ⟨q, u, e, hn⟩ := h1
  obtain ⟨q', u', e', hn'⟩ := h2
  obtain ⟨hW, hX, hq⟩ := sel_unique E.hθ hS E.hπ E.hπ1 e e'
  have hsur : surplus E q u = surplus E q' u' := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold realCost
    rw [← hX j]
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun h (_ : h ∈ Finset.univ) =>
      (e.kelly h).nonneg j) with h0 | h0
    · rw [← h0]; ring
    · rw [hq j h0]
  have hinc : ∀ h, income E q u s h = income E q' u' s h := fun h => by
    unfold income; rw [hW h s, hsur]
  funext h
  rw [hn h, hn' h]
  unfold next
  simp only [hinc]

/-- (ii) Every sequence of realised states gives exactly one path, and savings stay positive. -/
theorem path_exists_unique [Nonempty Hh] (E : Economy Sx J Hh) {S0 : Hh → ℝ}
    (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, Step E (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, Step E (T t) (ω t) (T (t + 1))) → T = S := by
  choose f hf using fun (S : {S : Hh → ℝ // ∀ h, 0 < S h}) (s : Sx) => step_exists E S.2 s
  let g : ℕ → {S : Hh → ℝ // ∀ h, 0 < S h} := fun t =>
    Nat.rec ⟨S0, hS0⟩ (fun n S => ⟨f S (ω n), step_pos E (hf S (ω n))⟩) t
  have hstep : ∀ t, Step E (g t).1 (ω t) (g (t + 1)).1 := fun t => hf (g t) (ω t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun T hT => ?_⟩
  funext t
  induction t with
  | zero => exact hT.1
  | succ n ih =>
      have h1 := hT.2 n
      rw [ih] at h1
      exact step_unique E (g n).2 h1 (hstep n)

/-- Issue proceeds equal the savings spent. -/
theorem spending (E : Economy Sx J Hh) {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : Eqm E S q u) : ∑ j, q j * (∑ h, u h j) = ∑ h, S h := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ => (e.kelly h).budget

theorem income_sum (E : Economy Sx J Hh) (q : J → ℝ) (u : Hh → J → ℝ) (s : Sx) :
    ∑ h, income E q u s h = ∑ j, E.R s j * (∑ h, u h j) + surplus E q u := by
  unfold income W
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, E.hς1, one_mul, Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- (iii) Resource accounts. -/
theorem accounts (E : Economy Sx J Hh) {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : Eqm E S q u) (s : Sx) :
    ∑ h, income E q u s h + ∑ j, realCost E u j
      = ∑ j, E.R s j * (∑ h, u h j) + ∑ h, S h := by
  rw [income_sum, ← spending E e]
  unfold surplus
  rw [Finset.sum_sub_distrib]
  ring

/-- Pooling preserves total income before saving. -/
theorem pool_conserves [Nonempty Hh] (E : Economy Sx J Hh) (q : J → ℝ) (u : Hh → J → ℝ) (s : Sx) :
    ∑ h, ((1 - E.τ) * income E q u s h + E.τ * ((∑ k, income E q u s k) / Fintype.card Hh))
      = ∑ h, income E q u s h := by
  have hN : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem next_sum_le [Nonempty Hh] (E : Economy Sx J Hh) {S : Hh → ℝ} {q : J → ℝ}
    {u : Hh → J → ℝ} (e : Eqm E S q u) (s : Sx) :
    ∑ h, next E q u s h ≤ E.b * ∑ h, income E q u s h := by
  rw [← pool_conserves E q u s, Finset.mul_sum]
  have ha : 0 ≤ (∑ k, income E q u s k) / (Fintype.card Hh : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun k _ => (income_pos E e s k).le) (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (E.hβb h)
    (add_nonneg (mul_nonneg (sub_nonneg.2 E.hτ1) (income_pos E e s h).le)
      (mul_nonneg E.hτ0 ha))

theorem b_pos [Nonempty Hh] (E : Economy Sx J Hh) : 0 < E.b :=
  let h := Classical.arbitrary Hh
  lt_of_lt_of_le (E.hβ h) (E.hβb h)

/-- (iv) One-period bound on total savings. -/
theorem total_step [Nonempty Hh] (E : Economy Sx J Hh) {M : ℝ}
    (hM : ∀ s, ∑ j, E.R s j * E.K j ≤ M) {S S' : Hh → ℝ} {s : Sx} (h : Step E S s S') :
    ∑ h, S' h ≤ E.b * (M + ∑ h, S h) := by
  obtain ⟨q, u, e, hn⟩ := h
  simp only [hn]
  refine le_trans (next_sum_le E e s) (mul_le_mul_of_nonneg_left ?_ (b_pos E).le)
  have h1 := accounts E e s
  have h2 : ∑ j, E.R s j * (∑ h, u h j) ≤ ∑ j, E.R s j * E.K j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by rw [e.clears j]; exact min_le_right _ _) (E.hR s j)
  have h3 : 0 ≤ ∑ j, realCost E u j := Finset.sum_nonneg fun j _ => by
    have h4 : 0 ≤ ∑ h, u h j := Finset.sum_nonneg fun h _ => (e.kelly h).nonneg j
    exact add_nonneg (mul_nonneg (E.hc j) h4)
      (div_nonneg (sq_nonneg _) (by have := E.hθ j; linarith))
  linarith [hM s]

/-- (iv) Totals stay below any level `B` with `b (M + B) ≤ B`. -/
theorem total_bounded [Nonempty Hh] (E : Economy Sx J Hh) {M B : ℝ}
    (hM : ∀ s, ∑ j, E.R s j * E.K j ≤ M) (hB : E.b * (M + B) ≤ B) {ω : ℕ → Sx}
    {S : ℕ → Hh → ℝ} (h0 : ∑ h, S 0 h ≤ B)
    (hstep : ∀ t, Step E (S t) (ω t) (S (t + 1))) (t : ℕ) : ∑ h, S t h ≤ B := by
  induction t with
  | zero => exact h0
  | succ n ih =>
      refine le_trans (total_step E hM (hstep n)) (le_trans ?_ hB)
      exact mul_le_mul_of_nonneg_left (by linarith) (b_pos E).le

/-- (v) Pooling gives every household a floor on its share of next savings, in every state. -/
theorem share_floor [Nonempty Hh] (E : Economy Sx J Hh) {S S' : Hh → ℝ} {s : Sx}
    (h : Step E S s S') (k : Hh) :
    E.β k * E.τ * ∑ h, S' h ≤ S' k * (Fintype.card Hh * E.b) := by
  have hN : (0 : ℝ) < Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  obtain ⟨q, u, e, hn⟩ := h
  simp only [hn]
  set Y := ∑ h, income E q u s h with hY
  have h1 : E.β k * (E.τ * (Y / Fintype.card Hh)) ≤ next E q u s k := by
    refine mul_le_mul_of_nonneg_left ?_ (E.hβ k).le
    have := mul_nonneg (sub_nonneg.2 E.hτ1) (income_pos E e s k).le
    linarith
  calc E.β k * E.τ * ∑ h, next E q u s h ≤ E.β k * E.τ * (E.b * Y) :=
        mul_le_mul_of_nonneg_left (next_sum_le E e s) (mul_nonneg (E.hβ k).le E.hτ0)
    _ = E.β k * (E.τ * (Y / Fintype.card Hh)) * (Fintype.card Hh * E.b) := by
        field_simp
    _ ≤ next E q u s k * (Fintype.card Hh * E.b) :=
        mul_le_mul_of_nonneg_right h1 (mul_pos hN (b_pos E)).le

/-- (vi) Total savings decide whether the second of two equal-payoff projects is financed. -/
theorem expansion_threshold [Nonempty Hh] {θ K c : Fin 2 → ℝ} (hθ : ∀ j, 0 < θ j)
    (hK : ∀ j, 0 < K j) (hc0 : c 0 = 0) (hc1 : 0 < c 1) (hbig : θ 0 * c 1 < K 0)
    {π : Hh → Sx → ℝ} {R : Sx → Fin 2 → ℝ} (same : ∀ s, R s 0 = R s 1) {S : Hh → ℝ}
    {q : Fin 2 → ℝ} {u : Hh → Fin 2 → ℝ} (e : SelEq θ K c π R S q u) :
    0 < ∑ h, u h 1 ↔ θ 0 * c 1 ^ 2 < ∑ h, S h := by
  have hr : ∀ h, resv (π h) R (S h) (u h) 0 = resv (π h) R (S h) (u h) 1 := fun h => by
    unfold resv; simp only [same]
  have holder : ∀ {j : Fin 2}, 0 < ∑ h, u h j → ∃ h, 0 < u h j := by
    intro j h
    by_contra hc
    push Not at hc
    exact absurd (Finset.sum_nonpos fun h _ => hc h) (not_le.2 h)
  have hf0 : 0 < ∑ h, u h 0 := (funded_iff hθ hK e 0).2 (by rw [hc0]; exact e.price_pos 0)
  have hq01 : q 0 ≤ q 1 := by
    obtain ⟨h, hh⟩ := holder hf0
    rw [← (e.kelly h).foc_eq 0 hh, hr h]
    exact (e.kelly h).foc_le 1
  have hsp : q 0 * (∑ h, u h 0) + q 1 * (∑ h, u h 1) = ∑ h, S h := by
    rw [← Fin.sum_univ_two fun j => q j * ∑ h, u h j]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => (e.kelly h).budget
  have hq0 := e.price_pos 0
  have hX0 : ∑ h, u h 0 = min (θ 0 * q 0) (K 0) := by
    rw [e.clears 0]; unfold supplyC; rw [hc0, sub_zero, max_eq_left hq0.le]
  constructor
  · intro h1
    have hq1 := (funded_iff hθ hK e 1).1 h1
    have hq10 : q 1 ≤ q 0 := by
      obtain ⟨h, hh⟩ := holder h1
      rw [← (e.kelly h).foc_eq 1 hh, ← hr h]
      exact (e.kelly h).foc_le 0
    have hcq : c 1 < q 0 := lt_of_lt_of_le hq1 hq10
    have hx : θ 0 * c 1 < ∑ h, u h 0 := by
      rw [hX0]; exact lt_min (mul_lt_mul_of_pos_left hcq (hθ 0)) hbig
    have h2 : c 1 * (θ 0 * c 1) < q 0 * ∑ h, u h 0 :=
      mul_lt_mul'' hcq hx hc1.le (mul_pos (hθ 0) hc1).le
    have h3 : 0 < q 1 * ∑ h, u h 1 := mul_pos (e.price_pos 1) h1
    nlinarith
  · intro h1
    by_contra hn
    have hz : ∑ h, u h 1 = 0 := le_antisymm (not_lt.1 hn)
      (Finset.sum_nonneg fun h _ => (e.kelly h).nonneg 1)
    have hq1 : q 1 ≤ c 1 := by
      by_contra h2
      exact hn ((funded_iff hθ hK e 1).2 (not_le.1 h2))
    have hq0c : q 0 ≤ c 1 := le_trans hq01 hq1
    have hx : ∑ h, u h 0 ≤ θ 0 * c 1 := by
      rw [hX0]
      exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hq0c (hθ 0).le)
    have h2 : q 0 * ∑ h, u h 0 ≤ c 1 * (θ 0 * c 1) := mul_le_mul hq0c hx hf0.le hc1.le
    rw [hz, mul_zero, add_zero] at hsp
    nlinarith

end EndogenousCycle

end

#print axioms EndogenousCycle.surplus_nonneg
#print axioms EndogenousCycle.step_exists
#print axioms EndogenousCycle.step_pos
#print axioms EndogenousCycle.step_unique
#print axioms EndogenousCycle.path_exists_unique
#print axioms EndogenousCycle.spending
#print axioms EndogenousCycle.accounts
#print axioms EndogenousCycle.pool_conserves
#print axioms EndogenousCycle.total_step
#print axioms EndogenousCycle.total_bounded
#print axioms EndogenousCycle.share_floor
#print axioms EndogenousCycle.expansion_threshold
