import ComplementUniqueness

/-! Stage 483 (draft): the joint issue equilibrium with overlapping payoffs is unique.

Stage 480 solved one log household's problem when issue `j` pays `R s j ≥ 0` per unit in state
`s` and payoffs overlap across states. Here several log households `h`, with their own beliefs
`π h` and savings `S h > 0`, buy units `u h j ≥ 0` at prices `q j`, and firms supply
`min(θ_j q_j, K_j)` (stage 429).

`Kelly`: the household's Kuhn–Tucker conditions. With wealth `W_s = Σ_j R s j u_j > 0` in every
state and reservation price `resv_j = S Σ_s π_s R s j / W_s`, the household spends `S`, every
price is at least the reservation price, and equals it for every issue held.

(i) `spend_bound`: under `Kelly`, `Σ_s π_s W_s(v)/W_s(u) ≤ q·v / S` for every `v ≥ 0`.
(ii) `kelly_kkt_optimal`: a `Kelly` portfolio maximises expected log utility over all affordable
     portfolios with positive wealth (so `Kelly` is the household optimum, corners included).
(iii) `house_overlap`: for two price systems with `Kelly` portfolios `u, u'`,
      `Σ_j (u_j − u'_j)(q_j − q'_j) ≤ 0`, with equality only if state wealth is the same.
(iv) `overlap_unique`: two equilibria have the same prices and give every household the same
     wealth in every state (beliefs positive). Unit holdings need not be unique: when issues
     are redundant, households can swap them without changing wealth.

Not proved here: existence of the equilibrium with overlapping payoffs. -/
noncomputable section
open scoped BigOperators

namespace OverlapUniqueness
open JointProduction ComplementUniqueness

variable {Sx J : Type*} [Fintype Sx] [Fintype J]

/-- Wealth in state `s` from units `u`. -/
def W (R : Sx → J → ℝ) (u : J → ℝ) (s : Sx) : ℝ := ∑ j, R s j * u j

/-- Reservation price of issue `j`. -/
def resv (π : Sx → ℝ) (R : Sx → J → ℝ) (S : ℝ) (u : J → ℝ) (j : J) : ℝ :=
  S * ∑ s, π s * R s j / W R u s

/-- Kuhn–Tucker conditions of the log household. -/
structure Kelly (π : Sx → ℝ) (R : Sx → J → ℝ) (S : ℝ) (q u : J → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ u j
  budget : ∑ j, q j * u j = S
  wpos : ∀ s, 0 < W R u s
  foc_le : ∀ j, resv π R S u j ≤ q j
  foc_eq : ∀ j, 0 < u j → resv π R S u j = q j

theorem resv_congr {π : Sx → ℝ} {R : Sx → J → ℝ} {S : ℝ} {u u' : J → ℝ}
    (h : ∀ s, W R u s = W R u' s) (j : J) : resv π R S u j = resv π R S u' j := by
  unfold resv; simp only [h]

/-- (i) The key bound. -/
theorem spend_bound {π : Sx → ℝ} {R : Sx → J → ℝ} {S : ℝ} {q u v : J → ℝ}
    (hk : Kelly π R S q u) (hS : 0 < S) (hv : ∀ j, 0 ≤ v j) :
    ∑ s, π s * (W R v s / W R u s) ≤ (∑ j, q j * v j) / S := by
  have e : ∑ s, π s * (W R v s / W R u s)
      = ∑ j, v j * (∑ s, π s * R s j / W R u s) := by
    have e1 : ∀ s, π s * (W R v s / W R u s) = ∑ j, v j * (π s * R s j / W R u s) := fun s => by
      rw [show W R v s = ∑ j, R s j * v j from rfl, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  rw [e, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  have hg : ∑ s, π s * R s j / W R u s ≤ q j / S := by
    rw [le_div_iff₀ hS, mul_comm]; exact hk.foc_le j
  calc v j * (∑ s, π s * R s j / W R u s) ≤ v j * (q j / S) :=
        mul_le_mul_of_nonneg_left hg (hv j)
    _ = q j * v j / S := by ring

/-- Expected log utility. -/
def EU (π : Sx → ℝ) (R : Sx → J → ℝ) (u : J → ℝ) : ℝ := ∑ s, π s * Real.log (W R u s)

/-- (ii) A `Kelly` portfolio is optimal among affordable portfolios. -/
theorem kelly_kkt_optimal {π : Sx → ℝ} {R : Sx → J → ℝ} {S : ℝ} {q u v : J → ℝ}
    (hk : Kelly π R S q u) (hS : 0 < S) (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1)
    (hv : ∀ j, 0 ≤ v j) (hWv : ∀ s, 0 < W R v s) (hbud : ∑ j, q j * v j ≤ S) :
    EU π R v ≤ EU π R u := by
  have h1 : ∀ s, π s * Real.log (W R v s) ≤ π s * Real.log (W R u s)
      + (π s * (W R v s / W R u s) - π s) := by
    intro s
    have hl := Real.log_le_sub_one_of_pos (div_pos (hWv s) (hk.wpos s))
    rw [Real.log_div (hWv s).ne' (hk.wpos s).ne'] at hl
    have := mul_le_mul_of_nonneg_left hl (hπ s)
    nlinarith
  have hs := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h1 s
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hπ1] at hs
  have hb := spend_bound hk hS hv
  have : (∑ j, q j * v j) / S ≤ 1 := by rw [div_le_one hS]; exact hbud
  unfold EU; linarith

/-- (iii) One household: monotonicity and its equality case. -/
theorem house_overlap {π : Sx → ℝ} {R : Sx → J → ℝ} {S : ℝ} {q q' u u' : J → ℝ}
    (hk : Kelly π R S q u) (hk' : Kelly π R S q' u') (hS : 0 < S) (hπ : ∀ s, 0 < π s)
    (hπ1 : ∑ s, π s = 1) :
    ∑ j, (u j - u' j) * (q j - q' j) ≤ 0 ∧
    (∑ j, (u j - u' j) * (q j - q' j) = 0 → ∀ s, W R u s = W R u' s) := by
  have hE : ∑ j, (u j - u' j) * (q j - q' j)
      = 2 * S - (∑ j, q j * u' j) - (∑ j, q' j * u j) := by
    have e : ∀ j, (u j - u' j) * (q j - q' j)
        = q j * u j + q' j * u' j - q j * u' j - q' j * u j := fun j => by ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, hk.budget, hk'.budget]
    ring
  have a1 := spend_bound hk hS hk'.nonneg
  have a2 := spend_bound hk' hS hk.nonneg
  set t : Sx → ℝ := fun s => π s * (W R u' s - W R u s) ^ 2 / (W R u s * W R u' s)
  have ht : ∀ s, t s = π s * (W R u' s / W R u s) + π s * (W R u s / W R u' s) - 2 * π s :=
    fun s => by
      have := (hk.wpos s).ne'; have := (hk'.wpos s).ne'
      simp only [t]; field_simp; ring
  have ht0 : ∀ s, 0 ≤ t s := fun s => by
    have := hk.wpos s; have := hk'.wpos s; have := hπ s
    simp only [t]; positivity
  have hsum : ∑ s, t s ≤ (∑ j, q j * u' j) / S + (∑ j, q' j * u j) / S - 2 := by
    simp only [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hπ1]
    linarith
  have hnn : 0 ≤ ∑ s, t s := Finset.sum_nonneg fun s _ => ht0 s
  have key : 2 * S ≤ (∑ j, q j * u' j) + (∑ j, q' j * u j) := by
    have : 2 ≤ (∑ j, q j * u' j) / S + (∑ j, q' j * u j) / S := by linarith
    rw [← add_div, le_div_iff₀ hS] at this
    linarith
  refine ⟨by rw [hE]; linarith, fun hz s => ?_⟩
  rw [hE] at hz
  have h2 : (∑ j, q j * u' j) / S + (∑ j, q' j * u j) / S = 2 := by
    rw [← add_div, div_eq_iff hS.ne']; linarith
  have hzero : ∑ s, t s = 0 := le_antisymm (by linarith) hnn
  have := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => ht0 s).1 hzero s (Finset.mem_univ _)
  simp only [t] at this
  rcases div_eq_zero_iff.1 this with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h (hπ s).ne'
    · have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h
      linarith
  · exact absurd h (mul_pos (hk.wpos s) (hk'.wpos s)).ne'

variable {Hh : Type*} [Fintype Hh]

/-- Joint equilibrium of the issues with overlapping payoffs. -/
structure OverlapEq (θ K : J → ℝ) (π : Hh → Sx → ℝ) (R : Sx → J → ℝ) (S : Hh → ℝ)
    (q : J → ℝ) (u : Hh → J → ℝ) : Prop where
  price_pos : ∀ j, 0 < q j
  kelly : ∀ h, Kelly (π h) R (S h) q (u h)
  clears : ∀ j, ∑ h, u h j = supplyAt (θ j) (K j) (q j)

/-- (iv) Uniqueness of prices and of every household's state wealth. -/
theorem overlap_unique (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} (hS : ∀ h, 0 < S h)
    (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) {q q' : J → ℝ} {u u' : Hh → J → ℝ}
    (e1 : OverlapEq θ K π R S q u) (e2 : OverlapEq θ K π R S q' u') :
    q = q' ∧ ∀ h s, W R (u h) s = W R (u' h) s := by
  set E : Hh → ℝ := fun h => ∑ j, (u h j - u' h j) * (q j - q' j)
  have hsum : ∑ j, (∑ h, u h j - ∑ h, u' h j) * (q j - q' j) = ∑ h, E h := by
    simp only [E]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  have hsup : 0 ≤ ∑ j, (∑ h, u h j - ∑ h, u' h j) * (q j - q' j) :=
    Finset.sum_nonneg fun j _ => by rw [e1.clears j, e2.clears j]; exact supply_mono (hθ j)
  have hle : ∀ h, E h ≤ 0 := fun h =>
    (house_overlap (e1.kelly h) (e2.kelly h) (hS h) (hπ h) (hπ1 h)).1
  have he0 : ∑ h, E h = 0 := le_antisymm (Finset.sum_nonpos fun h _ => hle h) (hsum ▸ hsup)
  have heach := (Finset.sum_eq_zero_iff_of_nonpos fun h _ => hle h).1 he0
  have hW : ∀ h s, W R (u h) s = W R (u' h) s := fun h =>
    (house_overlap (e1.kelly h) (e2.kelly h) (hS h) (hπ h) (hπ1 h)).2 (heach h (Finset.mem_univ _))
  -- someone holds every issue, so its price is that holder's reservation price
  have holder : ∀ {q : J → ℝ} {u : Hh → J → ℝ}, OverlapEq θ K π R S q u → ∀ j, ∃ h, 0 < u h j := by
    intro q u e j
    by_contra hc
    push Not at hc
    have h1 : ∑ h, u h j ≤ 0 := Finset.sum_nonpos fun h _ => hc h
    have h2 : 0 < supplyAt (θ j) (K j) (q j) := by
      unfold supplyAt; exact lt_min (mul_pos (hθ j) (e.price_pos j)) (hK j)
    rw [e.clears j] at h1
    linarith
  refine ⟨funext fun j => le_antisymm ?_ ?_, hW⟩
  · obtain ⟨h, hh⟩ := holder e1 j
    rw [← (e1.kelly h).foc_eq j hh, resv_congr (hW h)]
    exact (e2.kelly h).foc_le j
  · obtain ⟨h, hh⟩ := holder e2 j
    rw [← (e2.kelly h).foc_eq j hh, ← resv_congr (hW h)]
    exact (e1.kelly h).foc_le j

end OverlapUniqueness

end

#print axioms OverlapUniqueness.resv_congr
#print axioms OverlapUniqueness.spend_bound
#print axioms OverlapUniqueness.kelly_kkt_optimal
#print axioms OverlapUniqueness.house_overlap
#print axioms OverlapUniqueness.overlap_unique
