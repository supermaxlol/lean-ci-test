import PrimaryCRRAFormation

/-! Stage 408: joint same-date equilibrium of production and ownership demand.

Closes the sequential gap of stage 407 for one issue at one date. An enterprise chooses
capacity `k ∈ [0, K]` to maximise `q k − k² / (2θ)` at the market price `q`, taking `q`
as given. Buyers are the accepted CRRA households. A *joint equilibrium* is a price `q`
at which, simultaneously,
* the capacity choice is optimal at `q`;
* every buyer's holding is a global optimum at `q`;
* holdings clear the chosen capacity: `∑ a i = k`;
* production is funded by sale proceeds: `cost ≤ q k` (no borrowing).

Proved:
(i) `supply_optimal`: the optimum is `min(θ q, K)`;
(ii) `joint_exists`: a joint equilibrium exists whenever some buyer demands a positive
     amount at some positive price. The proof is the intermediate value theorem on
     excess demand, using the accepted continuity and monotonicity of actual CRRA demand;
(iii) `discrete_menu_no_joint`: with a discrete capacity menu a joint equilibrium can fail
     to exist (counterexample), so the continuum of capacities is a substantive assumption;
(iv) `joint_every_date`: the joint equilibrium exists at every date of any sequence of such
     economies.

Not proved: joint equilibrium of several issues at once, or of this issue with the
secondary ownership market of stage 400 on the same date; increasing-returns technologies;
uniqueness. -/
noncomputable section
open scoped BigOperators
open Set

namespace JointProduction
open PrimaryCRRA PrimaryCRRAFormation

def cost (θ k : ℝ) : ℝ := k ^ 2 / (2 * θ)
def profit (θ q k : ℝ) : ℝ := q * k - cost θ k
def supplyAt (θ K q : ℝ) : ℝ := min (θ * q) K

theorem supply_optimal {θ K q : ℝ} (hθ : 0 < θ) (hK : 0 < K) (hq : 0 < q) :
    supplyAt θ K q ∈ Icc 0 K ∧ ∀ k ∈ Icc 0 K, profit θ q k ≤ profit θ q (supplyAt θ K q) := by
  unfold supplyAt
  rcases le_total (θ * q) K with h | h
  · rw [min_eq_left h]
    refine ⟨⟨by positivity, h⟩, fun k _ => ?_⟩
    have key : profit θ q (θ * q) - profit θ q k = (k - θ * q) ^ 2 / (2 * θ) := by
      unfold profit cost; field_simp; ring
    have : 0 ≤ (k - θ * q) ^ 2 / (2 * θ) := by positivity
    linarith
  · rw [min_eq_right h]
    refine ⟨⟨hK.le, le_rfl⟩, fun k hk => ?_⟩
    have key : profit θ q K - profit θ q k = (K - k) * (q - (K + k) / (2 * θ)) := by
      unfold profit cost; field_simp; ring
    have h1 : 0 ≤ K - k := by linarith [hk.2]
    have h2 : (K + k) / (2 * θ) ≤ q := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [hk.2]
    have : 0 ≤ (K - k) * (q - (K + k) / (2 * θ)) := mul_nonneg h1 (by linarith)
    linarith

variable {I S : Type*} [Fintype I] [Fintype S]

/-- Joint same-date equilibrium of production and ownership demand. -/
structure Joint (E : Economy I S) (θ K q k : ℝ) (a : I → ℝ) : Prop where
  price_pos : 0 < q
  cap_mem : k ∈ Icc 0 K
  firm_optimal : ∀ x ∈ Icc 0 K, profit θ q x ≤ profit θ q k
  buyers_feasible : ∀ i, Feasible (E.buyers i) q (a i)
  buyers_optimal : ∀ i x, Feasible (E.buyers i) q x →
    value (E.buyers i) q x ≤ value (E.buyers i) q (a i)
  clears : ∑ i, a i = k
  funded : cost θ k ≤ q * k

theorem joint_exists (E : Economy I S) {θ K q0 : ℝ} (hθ : 0 < θ) (hK : 0 < K)
    (hq0 : 0 < q0) (hd : 0 < aggregate E q0) :
    ∃ q k a, Joint E θ K q k a := by
  set C := ∑ i, (E.buyers i).cash with hCdef
  set lo := min q0 (aggregate E q0 / θ) with hlodef
  set hi := max q0 (max (C / K) (K / θ)) + 1 with hhidef
  have hlo : 0 < lo := lt_min hq0 (div_pos hd hθ)
  have hlohi : lo ≤ hi := by
    have := min_le_left q0 (aggregate E q0 / θ)
    have := le_max_left q0 (max (C / K) (K / θ))
    linarith
  have hhi : 0 < hi := by linarith
  have hcont : ContinuousOn (fun q => aggregate E q - supplyAt θ K q) (Icc lo hi) := by
    apply ContinuousOn.sub
    · exact (aggregate_continuousOn E).mono (fun x hx => lt_of_lt_of_le hlo hx.1)
    · exact ((continuous_const.mul continuous_id).min continuous_const).continuousOn
  have hflo : 0 ≤ aggregate E lo - supplyAt θ K lo := by
    have h1 : supplyAt θ K lo ≤ θ * lo := min_le_left _ _
    have h2 : θ * lo ≤ aggregate E q0 := by
      have hm := min_le_right q0 (aggregate E q0 / θ)
      have : θ * lo ≤ θ * (aggregate E q0 / θ) := mul_le_mul_of_nonneg_left hm hθ.le
      rwa [mul_div_cancel₀ _ hθ.ne'] at this
    have h3 : aggregate E q0 ≤ aggregate E lo :=
      aggregate_antitone E hlo hq0 (min_le_left _ _)
    linarith
  have hfhi : aggregate E hi - supplyAt θ K hi ≤ 0 := by
    have hs : supplyAt θ K hi = K := by
      apply min_eq_right
      have h1 : K / θ < hi := by
        have := le_max_right (C / K) (K / θ)
        have := le_max_right q0 (max (C / K) (K / θ))
        linarith
      rw [div_lt_iff₀ hθ] at h1
      linarith
    have hagg : aggregate E hi ≤ C / hi := by
      have hsum : C / hi = ∑ i, (E.buyers i).cash / hi := by
        rw [hCdef]; simp only [div_eq_mul_inv, Finset.sum_mul]
      rw [hsum]
      unfold aggregate
      exact Finset.sum_le_sum fun i _ => (demand_upper (E.buyers i) hhi).le
    have hCK : C / hi ≤ K := by
      rw [div_le_iff₀ hhi]
      have h1 : C / K < hi := by
        have := le_max_left (C / K) (K / θ)
        have := le_max_right q0 (max (C / K) (K / θ))
        linarith
      rw [div_lt_iff₀ hK] at h1
      linarith
    rw [hs]
    linarith
  obtain ⟨q, hqI, hzero⟩ := intermediate_value_Icc' hlohi hcont ⟨hfhi, hflo⟩
  have hq : 0 < q := lt_of_lt_of_le hlo hqI.1
  obtain ⟨hmem, hopt⟩ := supply_optimal hθ hK hq
  have hz : aggregate E q - supplyAt θ K q = 0 := hzero
  refine ⟨q, supplyAt θ K q, fun i => demand (E.buyers i) q, hq, hmem, hopt,
    fun i => (demand_kkt (E.buyers i) hq).1,
    fun i x hx => actual_global_optimum (E.buyers i) hq hx, ?_, ?_⟩
  · show ∑ i, demand (E.buyers i) q = supplyAt θ K q
    have : aggregate E q = supplyAt θ K q := by linarith
    simpa [aggregate] using this
  · have h0 : profit θ q 0 = 0 := by simp [profit, cost]
    have := hopt 0 ⟨le_rfl, hK.le⟩
    rw [h0] at this
    unfold profit at this
    linarith

/-- With a discrete capacity menu, a joint equilibrium can fail to exist. Demand
`3 − q`, menu `{1, 2}`, cost 0 for one unit and `3/2` for two. -/
theorem discrete_menu_no_joint :
    ¬ ∃ q : ℝ, ∃ k : ℕ, (k = 1 ∨ k = 2) ∧ 3 - q = (k : ℝ) ∧
      ∀ k' : ℕ, (k' = 1 ∨ k' = 2) →
        q * k' - (if k' = 2 then (3 / 2 : ℝ) else 0) ≤ q * k - (if k = 2 then (3 / 2 : ℝ) else 0) := by
  rintro ⟨q, k, hk, hd, hopt⟩
  rcases hk with rfl | rfl
  · have := hopt 2 (Or.inr rfl)
    norm_num at hd this
    linarith
  · have := hopt 1 (Or.inl rfl)
    norm_num at hd this
    linarith

/-- The joint equilibrium at every date of a sequence of economies. -/
theorem joint_every_date (E : ℕ → Economy I S) (θ K q0 : ℕ → ℝ)
    (hθ : ∀ t, 0 < θ t) (hK : ∀ t, 0 < K t) (hq0 : ∀ t, 0 < q0 t)
    (hd : ∀ t, 0 < aggregate (E t) (q0 t)) :
    ∃ q k : ℕ → ℝ, ∃ a : ℕ → I → ℝ, ∀ t, Joint (E t) (θ t) (K t) (q t) (k t) (a t) := by
  choose q k a h using fun t => joint_exists (E t) (hθ t) (hK t) (hq0 t) (hd t)
  exact ⟨q, k, a, h⟩


/-- Non-vacuity witness for `joint_exists`: two buyers with cash `3`
and unit curvatures, income, weight and output, technology `θ = 1`,
capacity bound `K = 10`. At price `q0 = 1` each buyer's score at
holding `1` is `1 - 1 / 2 = 1 / 2 > 0`, so aggregate demand exceeds
`2 > 0`; the headline gives a same-date joint equilibrium of production
and ownership demand. -/
theorem witness_joint_exists :
    ∃ E : Economy (Fin 2) (Fin 2),
      (∀ i : Fin 2, (E.buyers i).cash = 3) ∧
      0 < aggregate E 1 ∧
      ∃ q k a, Joint E 1 10 q k a := by
  refine ⟨⟨fun _ : Fin 2 =>
        ⟨3, 1, fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ),
          fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ), by norm_num,
          by norm_num, fun _ => by norm_num, fun _ => by norm_num,
          fun _ => by norm_num, fun _ => by norm_num⟩,
      fun _ : Fin 2 => (1 : ℝ), fun _ => by norm_num, fun _ _ => rfl⟩,
    fun _ => rfl, ?_, ?_⟩
  · have hdem : ∀ i : Fin 2, 1 < demand
        ((⟨fun _ : Fin 2 =>
            ⟨3, 1, fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ),
              fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ), by norm_num,
              by norm_num, fun _ => by norm_num, fun _ => by norm_num,
              fun _ => by norm_num, fun _ => by norm_num⟩,
          fun _ : Fin 2 => (1 : ℝ), fun _ => by norm_num,
          fun _ _ => rfl⟩ : Economy (Fin 2) (Fin 2)).buyers i) 1 := by
      intro i
      refine positive_score_below _ (by norm_num) ⟨by norm_num, ?_⟩ ?_
      · norm_num [current]
      · norm_num [score, marginal, future, current, Fin.sum_univ_two,
          Real.rpow_neg_one]
    unfold aggregate
    rw [Fin.sum_univ_two]
    linarith [hdem 0, hdem 1]
  · refine joint_exists (θ := (1 : ℝ)) (K := (10 : ℝ)) (q0 := (1 : ℝ)) _
      (by norm_num) (by norm_num) (by norm_num) ?_
    have hdem : ∀ i : Fin 2, 1 < demand
        ((⟨fun _ : Fin 2 =>
            ⟨3, 1, fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ),
              fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ), by norm_num,
              by norm_num, fun _ => by norm_num, fun _ => by norm_num,
              fun _ => by norm_num, fun _ => by norm_num⟩,
          fun _ : Fin 2 => (1 : ℝ), fun _ => by norm_num,
          fun _ _ => rfl⟩ : Economy (Fin 2) (Fin 2)).buyers i) 1 := by
      intro i
      refine positive_score_below _ (by norm_num) ⟨by norm_num, ?_⟩ ?_
      · norm_num [current]
      · norm_num [score, marginal, future, current, Fin.sum_univ_two,
          Real.rpow_neg_one]
    unfold aggregate
    rw [Fin.sum_univ_two]
    linarith [hdem 0, hdem 1]

/-- NEGATIVE for `joint_exists`, dropping the named hypothesis
`hK : 0 < K`. The same economy, with aggregate demand at price `1`
positive as checked below, and `θ = 1`, but capacity bound `K = -1`:
a joint equilibrium would need capacity `k ∈ Icc 0 (-1)`, which is
empty, so none exists. -/
theorem joint_exists_NEGATIVE :
    ∃ E : Economy (Fin 2) (Fin 2),
      (∀ i : Fin 2, (E.buyers i).cash = 3) ∧
      0 < aggregate E 1 ∧
      ¬ (0 < (-1 : ℝ)) ∧
      ¬ ∃ q k a, Joint E 1 (-1) q k a := by
  refine ⟨⟨fun _ : Fin 2 =>
        ⟨3, 1, fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ),
          fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ), by norm_num,
          by norm_num, fun _ => by norm_num, fun _ => by norm_num,
          fun _ => by norm_num, fun _ => by norm_num⟩,
      fun _ : Fin 2 => (1 : ℝ), fun _ => by norm_num, fun _ _ => rfl⟩,
    fun _ => rfl, ?_, by norm_num, ?_⟩
  · have hdem : ∀ i : Fin 2, 1 < demand
        ((⟨fun _ : Fin 2 =>
            ⟨3, 1, fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ),
              fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ), by norm_num,
              by norm_num, fun _ => by norm_num, fun _ => by norm_num,
              fun _ => by norm_num, fun _ => by norm_num⟩,
          fun _ : Fin 2 => (1 : ℝ), fun _ => by norm_num,
          fun _ _ => rfl⟩ : Economy (Fin 2) (Fin 2)).buyers i) 1 := by
      intro i
      refine positive_score_below _ (by norm_num) ⟨by norm_num, ?_⟩ ?_
      · norm_num [current]
      · norm_num [score, marginal, future, current, Fin.sum_univ_two,
          Real.rpow_neg_one]
    unfold aggregate
    rw [Fin.sum_univ_two]
    linarith [hdem 0, hdem 1]
  · rintro ⟨q, k, a, hj⟩
    have hk := hj.cap_mem
    simp only [Set.mem_Icc] at hk
    linarith
end JointProduction

#print axioms JointProduction.supply_optimal
#print axioms JointProduction.joint_exists
#print axioms JointProduction.discrete_menu_no_joint
#print axioms JointProduction.joint_every_date
#print axioms JointProduction.witness_joint_exists
#print axioms JointProduction.joint_exists_NEGATIVE
