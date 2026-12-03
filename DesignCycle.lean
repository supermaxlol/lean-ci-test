import Mathlib

/-! Stage 521 (draft): majority votes on designs when beliefs differ.

With common beliefs owners agree (stage 514). Here three owners with equal holdings and log utility have different
beliefs over three states. Design `t` pays 2 in state `t` and 1 in the others. A mixture `a` of the designs pays
`1 + a_s` in state `s`.

(i) `two_designs`: between any two designs one is weakly preferred by at least half of the owners.
(ii) `pure_cycle`: the three designs form a majority cycle: each is beaten by another two to one.
(iii) `no_design`: no design, pure or mixed, is undefeated. Against every mixture some mixture is strictly preferred
      by two of the three owners.

So the unanimity of stage 514 does not extend to different beliefs, and neither does majority rule: a control rule
must restrict the options (two designs at a time, one dimension as in stage 501) or use something other than
majority voting.

Limits: one example, not a characterisation; it shows that no general existence theorem holds. -/
noncomputable section
open scoped BigOperators
open scoped Classical

namespace DesignCycle

/-- (i) Between two designs at least half weakly prefer one of them. -/
theorem two_designs {Hh : Type*} [Fintype Hh] (f g : Hh → ℝ) :
    (Fintype.card Hh : ℝ) ≤ 2 * ((Finset.univ.filter fun h => f h ≤ g h).card : ℝ) ∨
      (Fintype.card Hh : ℝ) ≤ 2 * ((Finset.univ.filter fun h => g h ≤ f h).card : ℝ) := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hu : (Finset.univ : Finset Hh) ⊆ (Finset.univ.filter fun h => f h ≤ g h) ∪
      (Finset.univ.filter fun h => g h ≤ f h) := fun h _ => by
    rcases le_total (f h) (g h) with a | a
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ h, a⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ h, a⟩)
  have h3 := le_trans (Finset.card_le_card hu) (Finset.card_union_le _ _)
  rw [Finset.card_univ] at h3
  have h4 : (Fintype.card Hh : ℝ) ≤ ((Finset.univ.filter fun h => f h ≤ g h).card : ℝ)
      + ((Finset.univ.filter fun h => g h ≤ f h).card : ℝ) := by exact_mod_cast h3
  linarith

/-- Beliefs of the three owners. -/
def bel : Fin 3 → Fin 3 → ℝ :=
  ![![3 / 6, 2 / 6, 1 / 6], ![1 / 6, 3 / 6, 2 / 6], ![2 / 6, 1 / 6, 3 / 6]]

/-- Design `t` pays 2 in state `t` and 1 elsewhere. -/
def pay (t s : Fin 3) : ℝ := if t = s then 2 else 1

/-- Expected log wealth of owner `h` under the mixture `a`. -/
def EUm (h : Fin 3) (a : Fin 3 → ℝ) : ℝ := ∑ s, bel h s * Real.log (∑ t, a t * pay t s)

theorem bel_pos (h s : Fin 3) : 0 < bel h s := by
  fin_cases h <;> fin_cases s <;> norm_num [bel]

theorem bel_sum (h : Fin 3) : ∑ s, bel h s = 1 := by
  fin_cases h <;> norm_num [bel, Fin.sum_univ_three]

/-- Expected log wealth for weights `p, q, r` (times six). -/
def V (p q r x y z : ℝ) : ℝ :=
  p * Real.log (1 + x) + q * Real.log (1 + y) + r * Real.log (1 + z)

theorem eum (a : Fin 3 → ℝ) (ha : a 0 + a 1 + a 2 = 1) :
    6 * EUm 0 a = V 3 2 1 (a 0) (a 1) (a 2) ∧ 6 * EUm 1 a = V 1 3 2 (a 0) (a 1) (a 2) ∧
      6 * EUm 2 a = V 2 1 3 (a 0) (a 1) (a 2) := by
  have w0 : ∑ t, a t * pay t 0 = 1 + a 0 := by
    simp [Fin.sum_univ_three, pay]; linarith
  have w1 : ∑ t, a t * pay t 1 = 1 + a 1 := by
    simp [Fin.sum_univ_three, pay]; linarith
  have w2 : ∑ t, a t * pay t 2 = 1 + a 2 := by
    simp [Fin.sum_univ_three, pay]; linarith
  refine ⟨?_, ?_, ?_⟩ <;>
  · unfold EUm V
    rw [Fin.sum_univ_three, w0, w1, w2]
    simp [bel]
    ring

/-- Moving `ε` from the second state to the first is a gain if the slope condition holds. -/
theorem move_gain {p r x y ε : ℝ} (hp : 0 < p) (hr : 0 < r) (hx : 0 ≤ x) (hε : 0 < ε)
    (hεy : ε ≤ y) (h : r * (1 + x + ε) < p * (1 + y - ε)) :
    p * Real.log (1 + x) + r * Real.log (1 + y)
      < p * Real.log (1 + (x + ε)) + r * Real.log (1 + (y - ε)) := by
  have hA : 0 < 1 + x := by linarith
  have hB : 0 < 1 + y := by linarith
  have hA' : 0 < 1 + (x + ε) := by linarith
  have hB' : 0 < 1 + (y - ε) := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hA hA')
  have h2 := Real.log_le_sub_one_of_pos (div_pos hB hB')
  rw [Real.log_div hA.ne' hA'.ne'] at h1
  rw [Real.log_div hB.ne' hB'.ne'] at h2
  have e1 : (1 + x) / (1 + (x + ε)) - 1 = -(ε / (1 + (x + ε))) := by
    rw [div_sub_one hA'.ne', ← neg_div]; congr 1; ring
  have e2 : (1 + y) / (1 + (y - ε)) - 1 = ε / (1 + (y - ε)) := by
    rw [div_sub_one hB'.ne']; congr 1; ring
  rw [e1] at h1
  rw [e2] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 hp.le
  have h4 := mul_le_mul_of_nonneg_left h2 hr.le
  have h5 : r * (ε / (1 + (y - ε))) < p * (ε / (1 + (x + ε))) := by
    rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ hB' hA']
    have := mul_lt_mul_of_pos_left h hε
    linarith
  linarith

/-- A common step for two owners. -/
theorem common_step {p r p' r' x y : ℝ} (hp : 0 < p) (hr : 0 < r) (hp' : 0 < p') (hr' : 0 < r')
    (hy : 0 < y) (h : r * (1 + x) < p * (1 + y)) (h' : r' * (1 + x) < p' * (1 + y)) :
    ∃ ε, 0 < ε ∧ ε ≤ y ∧ r * (1 + x + ε) < p * (1 + y - ε) ∧
      r' * (1 + x + ε) < p' * (1 + y - ε) := by
  set g := (p * (1 + y) - r * (1 + x)) / (2 * (p + r)) with hg
  set g' := (p' * (1 + y) - r' * (1 + x)) / (2 * (p' + r')) with hg'
  have hs : 0 < 2 * (p + r) := by linarith
  have hs' : 0 < 2 * (p' + r') := by linarith
  have g0 : 0 < g := div_pos (sub_pos.2 h) hs
  have g0' : 0 < g' := div_pos (sub_pos.2 h') hs'
  have e : g * (2 * (p + r)) = p * (1 + y) - r * (1 + x) := div_mul_cancel₀ _ hs.ne'
  have e' : g' * (2 * (p' + r')) = p' * (1 + y) - r' * (1 + x) := div_mul_cancel₀ _ hs'.ne'
  set ε := min y (min g g') with hε
  have k1 : ε ≤ y := min_le_left _ _
  have k2 : ε ≤ g := le_trans (min_le_right _ _) (min_le_left _ _)
  have k3 : ε ≤ g' := le_trans (min_le_right _ _) (min_le_right _ _)
  have m2 := mul_le_mul_of_nonneg_right k2 (by linarith : 0 ≤ p + r)
  have m3 := mul_le_mul_of_nonneg_right k3 (by linarith : 0 ≤ p' + r')
  have q2 := mul_pos g0 (by linarith : 0 < p + r)
  have q3 := mul_pos g0' (by linarith : 0 < p' + r')
  refine ⟨ε, lt_min hy (lt_min g0 g0'), k1, ?_, ?_⟩ <;> linarith

/-- Two of the three owners strictly prefer `(x', y', z')`. -/
def Two (x y z x' y' z' : ℝ) : Prop :=
  (V 3 2 1 x y z < V 3 2 1 x' y' z' ∧ V 1 3 2 x y z < V 1 3 2 x' y' z') ∨
  (V 1 3 2 x y z < V 1 3 2 x' y' z' ∧ V 2 1 3 x y z < V 2 1 3 x' y' z') ∨
  (V 2 1 3 x y z < V 2 1 3 x' y' z' ∧ V 3 2 1 x y z < V 3 2 1 x' y' z')

/-- Some admissible mixture is preferred by two owners. -/
def Beaten (x y z : ℝ) : Prop :=
  ∃ x' y' z' : ℝ, 0 ≤ x' ∧ 0 ≤ y' ∧ 0 ≤ z' ∧ x' + y' + z' = 1 ∧ Two x y z x' y' z'

/-- The example is symmetric under rotating states and owners. -/
theorem rotate {x y z : ℝ} (h : Beaten y z x) : Beaten x y z := by
  obtain ⟨x', y', z', hx, hy, hz, hs, ht⟩ := h
  have r1 : ∀ x y z : ℝ, V 3 2 1 y z x = V 1 3 2 x y z := fun x y z => by unfold V; ring
  have r2 : ∀ x y z : ℝ, V 1 3 2 y z x = V 2 1 3 x y z := fun x y z => by unfold V; ring
  have r3 : ∀ x y z : ℝ, V 2 1 3 y z x = V 3 2 1 x y z := fun x y z => by unfold V; ring
  refine ⟨z', x', y', hz, hx, hy, by linarith, ?_⟩
  unfold Two at ht ⊢
  rw [r1 x y z, r2 x y z, r3 x y z, r1 z' x' y', r2 z' x' y', r3 z' x' y'] at ht
  rcases ht with ht | ht | ht
  · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr ht)
  · exact Or.inl ht

/-- Too little on the first state relative to the second. -/
theorem beaten_up {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 ≤ z) (hs : x + y + z = 1)
    (h : 2 * (1 + x) < 3 * (1 + y)) : Beaten x y z := by
  obtain ⟨ε, he, hey, h1, h2⟩ := common_step (p := 3) (r := 2) (p' := 2) (r' := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hy h (by linarith)
  refine ⟨x + ε, y - ε, z, by linarith, by linarith, hz, by linarith, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
  · have := move_gain (by norm_num) (by norm_num) hx he hey h2
    unfold V; linarith
  · have := move_gain (by norm_num) (by norm_num) hx he hey h1
    unfold V; linarith

/-- Too much on the first state relative to the second. -/
theorem beaten_down {x y z : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x + y + z = 1)
    (h : 3 * (1 + y) < 2 * (1 + x)) : Beaten x y z := by
  obtain ⟨ε, he, hex, h1, h2⟩ := common_step (p := 2) (r := 3) (p' := 3) (r' := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx h (by linarith)
  refine ⟨x - ε, y + ε, z, by linarith, by linarith, hz, by linarith, Or.inl ⟨?_, ?_⟩⟩
  · have := move_gain (by norm_num) (by norm_num) hy he hex h1
    unfold V; linarith
  · have := move_gain (by norm_num) (by norm_num) hy he hex h2
    unfold V; linarith

/-- If a state has nothing, the mixture is beaten. -/
theorem beaten_zero {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hs : x + 0 + z = 1) : Beaten x 0 z := by
  rcases eq_or_lt_of_le hz with h | h
  · refine rotate (rotate ?_)
    rw [← h] at hs ⊢
    exact beaten_up le_rfl (by linarith) le_rfl (by linarith) (by linarith)
  · exact rotate (beaten_up le_rfl h hx (by linarith) (by linarith))

theorem always_beaten {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x + y + z = 1) :
    Beaten x y z := by
  rcases eq_or_lt_of_le hy with h | hy'
  · rw [← h] at hs ⊢; exact beaten_zero hx hz hs
  rcases eq_or_lt_of_le hz with h | hz'
  · refine rotate ?_
    rw [← h] at hs ⊢; exact beaten_zero hy hx (by linarith)
  rcases eq_or_lt_of_le hx with h | hx'
  · refine rotate (rotate ?_)
    rw [← h] at hs ⊢; exact beaten_zero hz hy (by linarith)
  rcases lt_trichotomy (2 * (1 + x)) (3 * (1 + y)) with a | a | a
  · exact beaten_up hx hy' hz hs a
  · rcases lt_trichotomy (2 * (1 + y)) (3 * (1 + z)) with b | b | b
    · exact rotate (beaten_up hy hz' hx (by linarith) b)
    · rcases lt_trichotomy (2 * (1 + z)) (3 * (1 + x)) with c | c | c
      · exact rotate (rotate (beaten_up hz hx' hy (by linarith) c))
      · linarith
      · exact rotate (rotate (beaten_down hz' hx hy (by linarith) c))
    · exact rotate (beaten_down hy' hz hx (by linarith) b)
  · exact beaten_down hx' hy hz hs a

/-- (iii) No design, pure or mixed, is undefeated. -/
theorem no_design (a : Fin 3 → ℝ) (ha : ∀ t, 0 ≤ a t) (hs : ∑ t, a t = 1) :
    ∃ b : Fin 3 → ℝ, (∀ t, 0 ≤ b t) ∧ ∑ t, b t = 1 ∧
      ∃ h k : Fin 3, h ≠ k ∧ EUm h a < EUm h b ∧ EUm k a < EUm k b := by
  rw [Fin.sum_univ_three] at hs
  obtain ⟨x', y', z', hx, hy, hz, hs', ht⟩ := always_beaten (ha 0) (ha 1) (ha 2) hs
  have hb : (![x', y', z'] : Fin 3 → ℝ) 0 + ![x', y', z'] 1 + ![x', y', z'] 2 = 1 := by
    simpa using hs'
  obtain ⟨a0, a1, a2⟩ := eum a hs
  obtain ⟨b0, b1, b2⟩ := eum ![x', y', z'] hb
  have c0 : (![x', y', z'] : Fin 3 → ℝ) 0 = x' := rfl
  have c1 : (![x', y', z'] : Fin 3 → ℝ) 1 = y' := rfl
  have c2 : (![x', y', z'] : Fin 3 → ℝ) 2 = z' := rfl
  rw [c0, c1, c2] at b0 b1 b2
  refine ⟨![x', y', z'], fun t => ?_, by rw [Fin.sum_univ_three]; exact hb, ?_⟩
  · fin_cases t
    · exact hx
    · exact hy
    · exact hz
  · rcases ht with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
    · exact ⟨0, 1, by decide, by linarith, by linarith⟩
    · exact ⟨1, 2, by decide, by linarith, by linarith⟩
    · exact ⟨2, 0, by decide, by linarith, by linarith⟩

/-- (ii) The pure designs form a majority cycle. -/
theorem pure_cycle :
    (V 3 2 1 0 1 0 < V 3 2 1 1 0 0 ∧ V 2 1 3 0 1 0 < V 2 1 3 1 0 0) ∧
    (V 3 2 1 0 0 1 < V 3 2 1 0 1 0 ∧ V 1 3 2 0 0 1 < V 1 3 2 0 1 0) ∧
    (V 1 3 2 1 0 0 < V 1 3 2 0 0 1 ∧ V 2 1 3 1 0 0 < V 2 1 3 0 0 1) := by
  have h2 : 0 < Real.log (1 + 1) := Real.log_pos (by norm_num)
  unfold V
  simp only [add_zero, Real.log_one, mul_zero, zero_add]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

end DesignCycle

end

#print axioms DesignCycle.two_designs
#print axioms DesignCycle.pure_cycle
#print axioms DesignCycle.no_design
#print axioms DesignCycle.bel_pos
#print axioms DesignCycle.bel_sum
