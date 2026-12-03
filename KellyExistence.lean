import OverlapUniqueness
import IncompleteMarketsExistence

/-! Stage 488 (draft): a Kelly portfolio exists at every positive price vector.

Stage 480 showed that a portfolio satisfying the Kelly (Kuhn–Tucker) conditions is optimal for a
log household when issue `j` pays `R s j ≥ 0` per unit in state `s`, and stage 483 used the
structure `Kelly`; existence of such a portfolio in general was open.

Assume `π s > 0`, `Σ π = 1`, `R s j ≥ 0`, every state is covered (`∀ s, ∃ j, R s j > 0`), prices
`q j > 0` and savings `S > 0`.

(i) `wealth_le`: every affordable portfolio has state wealth at most `M = Σ_s Σ_j R s j S/q_j + 1`.
(ii) `wealth_floor`: an affordable portfolio with positive wealth and expected log utility at least
     that of the equal-spending portfolio `u⁰` has wealth at least `exp((EU(u⁰) − log M)/π_s)` in
     state `s`.
(iii) `kelly_exists`: there is a portfolio satisfying `Kelly π R S q u` (nonnegative, full budget,
      positive wealth, `resv_j ≤ q_j` for all `j`, with equality where `u_j > 0`). It is obtained by
      maximising over a compact set and perturbing along `u(1 − t/S) + t e_j/q_j`, which stays
      affordable and nonnegative for `0 ≤ t ≤ S` without any support condition.
(iv) `kelly_exists_optimal`: the same portfolio maximises expected log utility over all affordable
     portfolios with positive wealth (stage 483, `kelly_kkt_optimal`).

This is the household problem at given prices. It does not prove existence of the joint issue
equilibrium with overlapping payoffs (prices that clear supply), which stays open. -/
noncomputable section
open scoped BigOperators
open Filter Topology Set
open scoped Classical

namespace KellyExistence
open OverlapUniqueness

variable {Sx J : Type*} [Fintype Sx] [Fintype J]

/-- Wealth bound. -/
def Mb (R : Sx → J → ℝ) (q : J → ℝ) (S : ℝ) : ℝ := ∑ s, ∑ j, R s j * (S / q j) + 1

/-- Equal-spending portfolio. -/
def u0 (q : J → ℝ) (S : ℝ) : J → ℝ := fun j => S / (Fintype.card J * q j)

/-- The compact search set. -/
def Kset (π : Sx → ℝ) (R : Sx → J → ℝ) (q : J → ℝ) (S : ℝ) : Set (J → ℝ) :=
  {u | (∀ j, 0 ≤ u j) ∧ ∑ j, q j * u j ≤ S ∧
    ∀ s, Real.exp ((EU π R (u0 q S) - Real.log (Mb R q S)) / π s) ≤ W R u s}

theorem unit_le {q v : J → ℝ} {S : ℝ} (hq : ∀ j, 0 < q j) (hv : ∀ j, 0 ≤ v j)
    (hb : ∑ j, q j * v j ≤ S) (j : J) : v j ≤ S / q j := by
  rw [le_div_iff₀ (hq j), mul_comm]
  exact le_trans (Finset.single_le_sum (fun k _ => mul_nonneg (hq k).le (hv k))
    (Finset.mem_univ j)) hb

/-- (i) Wealth bound. -/
theorem wealth_le {R : Sx → J → ℝ} {q v : J → ℝ} {S : ℝ} (hR : ∀ s j, 0 ≤ R s j)
    (hq : ∀ j, 0 < q j) (hS : 0 < S) (hv : ∀ j, 0 ≤ v j) (hb : ∑ j, q j * v j ≤ S) (s : Sx) :
    W R v s ≤ Mb R q S := by
  have h1 : W R v s ≤ ∑ j, R s j * (S / q j) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (unit_le hq hv hb j) (hR s j)
  have h2 : ∑ j, R s j * (S / q j) ≤ ∑ s, ∑ j, R s j * (S / q j) :=
    Finset.single_le_sum (f := fun s => ∑ j, R s j * (S / q j))
      (fun t _ => Finset.sum_nonneg fun j _ => mul_nonneg (hR t j) (div_pos hS (hq j)).le)
      (Finset.mem_univ s)
  unfold Mb; linarith

theorem Mb_ge_one {R : Sx → J → ℝ} {q : J → ℝ} {S : ℝ} (hR : ∀ s j, 0 ≤ R s j)
    (hq : ∀ j, 0 < q j) (hS : 0 < S) : 1 ≤ Mb R q S := by
  unfold Mb
  have : 0 ≤ ∑ s, ∑ j, R s j * (S / q j) := Finset.sum_nonneg fun s _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hR s j) (div_pos hS (hq j)).le
  linarith

/-- (ii) Wealth floor. -/
theorem wealth_floor {π : Sx → ℝ} {R : Sx → J → ℝ} {q v : J → ℝ} {S E : ℝ}
    (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (hR : ∀ s j, 0 ≤ R s j) (hq : ∀ j, 0 < q j)
    (hS : 0 < S) (hv : ∀ j, 0 ≤ v j) (hb : ∑ j, q j * v j ≤ S) (hW : ∀ s, 0 < W R v s)
    (hE : E ≤ EU π R v) (s : Sx) :
    Real.exp ((E - Real.log (Mb R q S)) / π s) ≤ W R v s := by
  have hM := Mb_ge_one hR hq hS
  have hlM : 0 ≤ Real.log (Mb R q S) := Real.log_nonneg hM
  have hterm : ∀ t, 0 ≤ π t * (Real.log (Mb R q S) - Real.log (W R v t)) := fun t =>
    mul_nonneg (hπ t).le (sub_nonneg.2 (Real.log_le_log (hW t) (wealth_le hR hq hS hv hb t)))
  have hsum : ∑ t, π t * (Real.log (Mb R q S) - Real.log (W R v t))
      = Real.log (Mb R q S) - EU π R v := by
    simp only [mul_sub, Finset.sum_sub_distrib, EU, ← Finset.sum_mul, hπ1, one_mul]
  have h1 := Finset.single_le_sum (fun t _ => hterm t) (Finset.mem_univ s)
  rw [hsum] at h1
  have h2 : E - Real.log (Mb R q S) ≤ π s * Real.log (W R v s) := by
    nlinarith [mul_nonneg (hπ s).le hlM]
  have h3 : (E - Real.log (Mb R q S)) / π s ≤ Real.log (W R v s) := by
    rw [div_le_iff₀ (hπ s)]; linarith
  calc Real.exp ((E - Real.log (Mb R q S)) / π s) ≤ Real.exp (Real.log (W R v s)) :=
        Real.exp_le_exp.2 h3
    _ = W R v s := Real.exp_log (hW s)

/-- Sums along the perturbation `u(1 − t/S) + t e_j/q_j`. -/
theorem lin_sum (c u q : J → ℝ) (a t : ℝ) (j : J) :
    ∑ k, c k * (u k * a + t * (if k = j then 1 / q j else 0))
      = (∑ k, c k * u k) * a + t * (c j / q j) := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

/-- (iii) Existence of a Kelly portfolio. -/
theorem kelly_exists [Nonempty J] {π : Sx → ℝ} {R : Sx → J → ℝ} {q : J → ℝ} {S : ℝ}
    (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (hR : ∀ s j, 0 ≤ R s j)
    (hcov : ∀ s, ∃ j, 0 < R s j) (hq : ∀ j, 0 < q j) (hS : 0 < S) :
    ∃ u, Kelly π R S q u := by
  have hc : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  -- the equal-spending portfolio
  have hu0 : ∀ j, 0 ≤ u0 q S j := fun j => by unfold u0; have := hq j; positivity
  have hb0 : ∑ j, q j * u0 q S j ≤ S := by
    have e : ∀ j, q j * u0 q S j = S / Fintype.card J := fun j => by
      unfold u0; have := (hq j).ne'; field_simp
    simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp; exact le_refl _
  have hW0 : ∀ s, 0 < W R (u0 q S) s := fun s => by
    obtain ⟨j, hj⟩ := hcov s
    refine Finset.sum_pos' (fun k _ => mul_nonneg (hR s k) (hu0 k)) ⟨j, Finset.mem_univ j, ?_⟩
    unfold u0; have := hq j; positivity
  -- compactness
  have hWc : ∀ s, Continuous fun u : J → ℝ => W R u s := fun s => by unfold W; fun_prop
  set K := Kset π R q S with hK
  have hKeq : K = (⋂ j, {u : J → ℝ | 0 ≤ u j}) ∩ {u | ∑ j, q j * u j ≤ S} ∩
      ⋂ s, {u | Real.exp ((EU π R (u0 q S) - Real.log (Mb R q S)) / π s) ≤ W R u s} := by
    ext u
    simp only [hK, Kset, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
  have hcl : IsClosed K := by
    rw [hKeq]
    refine ((isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun s => isClosed_le continuous_const (hWc s))
  have hcpt : IsCompact K := by
    refine (isCompact_univ_pi fun j => isCompact_Icc (a := (0 : ℝ)) (b := S / q j)).of_isClosed_subset
      hcl fun u hu => Set.mem_univ_pi.2 fun j => ⟨hu.1 j, unit_le hq hu.1 hu.2.1 j⟩
  have hfloor : ∀ u ∈ K, ∀ s, 0 < W R u s := fun u hu s =>
    lt_of_lt_of_le (Real.exp_pos _) (hu.2.2 s)
  have hmem0 : u0 q S ∈ K :=
    ⟨hu0, hb0, wealth_floor hπ hπ1 hR hq hS hu0 hb0 hW0 le_rfl⟩
  have hcont : ContinuousOn (EU π R) K := by
    show ContinuousOn (fun u => ∑ s, π s * Real.log (W R u s)) K
    exact continuousOn_finsetSum _ fun s _ => continuousOn_const.mul
      ((hWc s).continuousOn.log fun u hu => (hfloor u hu s).ne')
  obtain ⟨u, huK, hmax⟩ := hcpt.exists_isMaxOn ⟨_, hmem0⟩ hcont
  have hWu := hfloor u huK
  -- global optimality among affordable portfolios with positive wealth
  have hopt : ∀ v : J → ℝ, (∀ j, 0 ≤ v j) → ∑ j, q j * v j ≤ S → (∀ s, 0 < W R v s) →
      EU π R v ≤ EU π R u := by
    intro v hv hb hW
    by_cases hE : EU π R (u0 q S) ≤ EU π R v
    · exact hmax ⟨hv, hb, wealth_floor hπ hπ1 hR hq hS hv hb hW hE⟩
    · push Not at hE
      exact le_trans hE.le (hmax hmem0)
  -- first-order condition foc_le, from the scaling perturbation
  have hfoc : ∀ j, resv π R S u j ≤ q j := by
    intro j
    set c : Sx → ℝ := fun s => R s j / q j - W R u s / S with hcdef
    set p : ℝ → J → ℝ := fun t k => u k * (1 - t / S) + t * (if k = j then 1 / q j else 0)
      with hp
    have hWp : ∀ t s, W R (p t) s = W R u s + t * c s := fun t s => by
      show ∑ k, R s k * (u k * (1 - t / S) + t * (if k = j then 1 / q j else 0)) = _
      rw [lin_sum]; simp only [hcdef]; unfold W; field_simp; ring
    have hg : ∀ t, EU π R (p t) = ∑ s, π s * Real.log (W R u s + t * c s) := fun t => by
      unfold EU; simp only [hWp]
    have hd : HasDerivAt (fun t => ∑ s, π s * Real.log (W R u s + t * c s))
        (∑ s, π s * (c s / W R u s)) 0 := by
      refine HasDerivAt.fun_sum fun s _ => ?_
      have h1 : HasDerivAt (fun t : ℝ => W R u s + t * c s) (c s) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (c s)).const_add (W R u s)
      have h2 := (h1.log (by simp only [zero_mul, add_zero]; exact (hWu s).ne')).const_mul (π s)
      convert h2 using 2; simp
    have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), (fun t => ∑ s, π s * Real.log (W R u s + t * c s)) t ≤
        (fun t => ∑ s, π s * Real.log (W R u s + t * c s)) 0 := by
      filter_upwards [Ioo_mem_nhdsGT hS] with t ht
      have ht0 := ht.1; have htS := ht.2
      have h1t : 0 < 1 - t / S := by rw [sub_pos, div_lt_one hS]; exact htS
      simp only [← hg, zero_mul, add_zero]
      have e0 : EU π R u = ∑ s, π s * Real.log (W R u s) := rfl
      rw [← e0]
      refine hopt (p t) (fun k => ?_) ?_ (fun s => ?_)
      · show 0 ≤ u k * (1 - t / S) + t * (if k = j then 1 / q j else 0)
        have := huK.1 k
        have : 0 ≤ (if k = j then 1 / q j else 0) := by
          split_ifs
          · exact (one_div_pos.2 (hq j)).le
          · exact le_rfl
        positivity
      · show ∑ k, q k * (u k * (1 - t / S) + t * (if k = j then 1 / q j else 0)) ≤ S
        rw [lin_sum, div_self (hq j).ne']
        have hb := huK.2.1
        have hmul : (∑ k, q k * u k) * (1 - t / S) ≤ S * (1 - t / S) :=
          mul_le_mul_of_nonneg_right hb h1t.le
        have hsub : S * (1 - t / S) = S - t := by field_simp
        linarith
      · rw [hWp]
        have : W R u s + t * c s = W R u s * (1 - t / S) + t * (R s j / q j) := by
          simp only [hcdef]; field_simp; ring
        rw [this]
        have := hWu s
        have : 0 ≤ R s j / q j := div_nonneg (hR s j) (hq j).le
        positivity
    have hD := IncompleteMarketsExistence.deriv_nonpos _ _ hd hle
    have hsplit : ∑ s, π s * (c s / W R u s)
        = (∑ s, π s * R s j / W R u s) / q j - 1 / S := by
      have e : ∀ s, π s * (c s / W R u s) = π s * R s j / W R u s / q j - π s / S := fun s => by
        simp only [hcdef]; have := (hWu s).ne'; have := (hq j).ne'; field_simp
      simp only [e, Finset.sum_sub_distrib, ← Finset.sum_div, hπ1]
    rw [hsplit, sub_nonpos, div_le_div_iff₀ (hq j) hS, one_mul] at hD
    unfold resv; linarith
  -- the budget identity  Σ_j u_j resv_j = S
  have hid : ∑ j, u j * resv π R S u j = S := by
    have key : ∀ s, ∑ j, u j * (S * (π s * R s j / W R u s)) = S * π s := fun s => by
      have hw := (hWu s).ne'
      have e : ∑ j, u j * (S * (π s * R s j / W R u s))
          = S * π s / W R u s * ∑ j, R s j * u j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, show (∑ j, R s j * u j) = W R u s from rfl]; field_simp
    unfold resv
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [key, ← Finset.mul_sum, hπ1, mul_one]
  have hle1 : ∀ j, u j * resv π R S u j ≤ q j * u j := fun j => by
    rw [mul_comm (q j)]; exact mul_le_mul_of_nonneg_left (hfoc j) (huK.1 j)
  have hbud : ∑ j, q j * u j = S :=
    le_antisymm huK.2.1 (hid ▸ Finset.sum_le_sum fun j _ => hle1 j)
  refine ⟨u, huK.1, hbud, hWu, hfoc, fun j hj => ?_⟩
  by_contra hne
  have hlt : resv π R S u j < q j := lt_of_le_of_ne (hfoc j) hne
  have : ∑ j, u j * resv π R S u j < ∑ j, q j * u j :=
    Finset.sum_lt_sum (fun k _ => hle1 k) ⟨j, Finset.mem_univ j, by
      rw [mul_comm (q j)]; exact mul_lt_mul_of_pos_left hlt hj⟩
  linarith

/-- (iv) The Kelly portfolio solves the household problem. -/
theorem kelly_exists_optimal [Nonempty J] {π : Sx → ℝ} {R : Sx → J → ℝ} {q : J → ℝ} {S : ℝ}
    (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (hR : ∀ s j, 0 ≤ R s j)
    (hcov : ∀ s, ∃ j, 0 < R s j) (hq : ∀ j, 0 < q j) (hS : 0 < S) :
    ∃ u, Kelly π R S q u ∧ ∀ v : J → ℝ, (∀ j, 0 ≤ v j) → (∀ s, 0 < W R v s) →
      ∑ j, q j * v j ≤ S → EU π R v ≤ EU π R u := by
  obtain ⟨u, hk⟩ := kelly_exists hπ hπ1 hR hcov hq hS
  exact ⟨u, hk, fun v hv hWv hb =>
    kelly_kkt_optimal hk hS (fun s => (hπ s).le) hπ1 hv hWv hb⟩

end KellyExistence

end

#print axioms KellyExistence.wealth_le
#print axioms KellyExistence.wealth_floor
#print axioms KellyExistence.lin_sum
#print axioms KellyExistence.kelly_exists
#print axioms KellyExistence.kelly_exists_optimal
