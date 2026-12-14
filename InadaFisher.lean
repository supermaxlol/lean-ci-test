import MixedFisher

/-! Stage 668 (draft): the Inada argument for 661 with risk aversion below one.

Stage 661 assumed the certainty equivalent `M k` has a supergradient and directional derivatives at EVERY holding of
positive value. For CRRA with risk aversion below one (661's `δ ∈ (−1, 0)`) this fails: a holding can have positive
value while paying nothing in some state the household thinks possible, and there the marginal value of an issue
paying in that state is infinite. Here those properties are required only on a set `P k` ("positive wealth in every
believed state"), and outside `P k` we assume the Inada property instead:

`inada`: if `z` has positive value but `z ∉ P k`, some issue `j` with `z j = 0` has infinite marginal value,
`(M k (z + t e_j) − M k z) / t → ∞` as `t ↓ 0`.

(i)   `max_inP`: every Eisenberg–Gale maximiser has `x k ∈ P k` for all `k`. If not, take the Inada issue `j`.
      Spare supply of `j`: give some to `k`, the objective rises. No spare supply: some `i ≠ k` holds `a > 0` of `j`;
      move `t a` from `i` to `k`. By concavity `M i` falls at most by the factor `1 − t` (loss ≤ `2 B_i t` in log),
      while `k`'s log value rises faster than any multiple of `t` (Inada + continuity). Contradiction.
(ii)  `transfer`, `unsold`, `euler_loc`: 661's first-order conditions, now using derivatives only at the maximiser.
(iii) `equilibrium`: 661's equilibrium (clearing, positive prices, binding budgets, optimal holdings) under the
      weaker hypotheses.

For CRRA with risk aversion `γ ∈ (0, 1)`: `P k` = holdings with positive wealth in every state of positive belief;
concavity is 660 `M_concave`; at a holding with zero wealth in such a state `s`, any issue `j` paying in `s` has
`z j = 0`, and `M(z + t e_j) − M z ≥ c t^{1−γ}` with `c > 0` (convexity of `S ↦ S^{1/(1−γ)}`), so the slope is at
least `c t^{−γ} → ∞` (on paper; the abstract theorem is in Lean). This closes 661's "Inada argument (paper only)".
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Set Finset Filter Topology

namespace InadaFisher
open MixedFisher (C Feas F e q deriv_nonpos eg_exists_of)

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Nonempty ι]

/-- Unit holding of issue `j`. -/
def u (j : J) : J → ℝ := fun l => if l = j then 1 else 0

/-- Certainty equivalents that are smooth only on `P k`, with the Inada property outside. -/
structure CEI (M : ι → (J → ℝ) → ℝ) (g : ι → (J → ℝ) → J → ℝ) (P : ι → Set (J → ℝ)) : Prop where
  cont : ∀ k, ContinuousOn (M k) C
  nonneg : ∀ k z, z ∈ C → 0 ≤ M k z
  hom : ∀ k z (t : ℝ), z ∈ C → 0 < t → M k (t • z) = t * M k z
  conc : ∀ k, ConcaveOn ℝ C (M k)
  PC : ∀ k z, z ∈ P k → z ∈ C ∧ 0 < M k z
  sup : ∀ k z, z ∈ P k → ∀ z' ∈ C, M k z' ≤ M k z + ∑ j, g k z j * (z' j - z j)
  deriv : ∀ k z, z ∈ P k → ∀ d : J → ℝ, HasDerivAt (fun ε : ℝ => M k (z + ε • d)) (∑ j, g k z j * d j) 0
  gnn : ∀ k z j, z ∈ P k → 0 ≤ g k z j
  one : ∀ k, 0 < M k (fun _ => 1)
  inada : ∀ k z, z ∈ C → 0 < M k z → z ∉ P k → ∃ j, z j = 0 ∧
    Tendsto (fun t : ℝ => (M k (z + t • u j) - M k z) / t) (𝓝[>] 0) atTop

variable {M : ι → (J → ℝ) → ℝ} {g : ι → (J → ℝ) → J → ℝ} {P : ι → Set (J → ℝ)}

lemma log_gain {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (b - a) / b ≤ Real.log b - Real.log a := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne', inv_div] at h
  have : 1 - a / b = (b - a) / b := by field_simp
  linarith

lemma log_loss {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 2) : -(2 * t) ≤ Real.log (1 - t) := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - t by linarith)
  have h2 : 1 / (1 - t) ≤ 1 + 2 * t := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  rw [one_div] at h2
  linarith

omit [Nonempty ι] in
/-- (i) Every Eisenberg–Gale maximiser lies in the smooth region. -/
theorem max_inP (hM : CEI M g P) {B : ι → ℝ} (hB : ∀ k, 0 < B k) {x : ι → J → ℝ} (hx : Feas x)
    (hu : ∀ k, 0 < M k (x k)) (hopt : ∀ y, Feas y → (∀ k, 0 < M k (y k)) → F B M y ≤ F B M x) :
    ∀ k, x k ∈ P k := by
  intro k
  by_contra hkP
  obtain ⟨j, hj0, hsl⟩ := hM.inada k (x k) (hx.1 k) (hu k) hkP
  have hpath : ∀ t : ℝ, 0 ≤ t → x k + t • u j ∈ C := fun t ht l => by
    simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> nlinarith [hx.1 k l]
  have hφc : Tendsto (fun t : ℝ => M k (x k + t • u j)) (𝓝[>] 0) (𝓝 (M k (x k))) := by
    have h1 : ContinuousWithinAt (M k) C ((fun t : ℝ => x k + t • u j) 0) := by
      simp only [zero_smul, add_zero]; exact hM.cont k (x k) (hx.1 k)
    have hmap : Set.MapsTo (fun t : ℝ => x k + t • u j) (Ici 0) C := fun t ht => hpath t ht
    have hcw : ContinuousWithinAt (fun t : ℝ => M k (x k + t • u j)) (Ici 0) 0 :=
      h1.comp (f := fun t : ℝ => x k + t • u j)
        (continuous_const.add (continuous_id.smul continuous_const)).continuousWithinAt hmap
    simpa using (hcw.mono Ioi_subset_Ici_self).tendsto
  -- the value of `k` rises right away
  have hgain : ∀ᶠ t in 𝓝[>] (0 : ℝ), M k (x k) < M k (x k + t • u j) := by
    filter_upwards [hsl.eventually (eventually_gt_atTop 0), self_mem_nhdsWithin] with t h1 h2
    have := (div_pos_iff_of_pos_right (show (0 : ℝ) < t from h2)).1 h1
    linarith
  -- the objective along a change of `k` and one other household
  have hsplit : ∀ i, i ≠ k → ∀ z : ι → J → ℝ, (∀ l, l ≠ k → l ≠ i → z l = x l) →
      F B M z - F B M x = B k * (Real.log (M k (z k)) - Real.log (M k (x k))) +
        B i * (Real.log (M i (z i)) - Real.log (M i (x i))) := by
    intro i hik z hz
    unfold F
    rw [← sum_sub_distrib, sum_eq_add_of_mem k i (Finset.mem_univ _) (Finset.mem_univ _) (Ne.symm hik)
      fun l _ hl => by rw [hz l hl.1 hl.2, sub_self]]
    ring
  rcases (hx.2 j).lt_or_eq with hlt | heq
  · -- spare supply of `j`: give some to `k`
    set d : ι → J → ℝ := fun l m => if l = k then u j m else 0
    have hyk : ∀ t : ℝ, (x + t • d) k = x k + t • u j := fun t => by
      funext m; simp [d]
    have hyl : ∀ t : ℝ, ∀ l, l ≠ k → (x + t • d) l = x l := fun t l hl => by
      funext m; simp [d, hl]
    have hfe : ∀ᶠ t in 𝓝[>] (0 : ℝ), Feas (x + t • d) := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hlt)] with t ht
      refine ⟨fun l => ?_, fun m => ?_⟩
      · by_cases hl : l = k
        · subst hl; rw [hyk]; exact hpath t ht.1.le
        · rw [hyl t l hl]; exact hx.1 l
      · have hs : ∑ l, (x + t • d) l m = ∑ l, x l m + t * u j m := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib]
          congr 1
          rw [sum_eq_single k (fun l _ hl => by simp [d, hl]) (fun h => absurd (Finset.mem_univ k) h)]
          simp [d]
        rw [hs]
        by_cases hm : m = j
        · have hu1 : u j m = 1 := by simp [u, hm]
          rw [hu1, mul_one, hm]; linarith [ht.2]
        · simp only [u, ite_eq_right hm, mul_zero, add_zero]; exact hx.2 m
    obtain ⟨t, hF, hg⟩ := (hfe.and hgain).exists
    have hpos : ∀ l, 0 < M l ((x + t • d) l) := fun l => by
      by_cases hl : l = k
      · subst hl; rw [hyk]; exact (hu l).trans hg
      · rw [hyl t l hl]; exact hu l
    have hle := hopt _ hF hpos
    have hlt' : F B M x < F B M (x + t • d) := by
      unfold F
      rw [← add_sum_erase _ _ (Finset.mem_univ k), ← add_sum_erase _ _ (Finset.mem_univ k)]
      have hrest : ∑ l ∈ univ.erase k, B l * Real.log (M l ((x + t • d) l)) =
          ∑ l ∈ univ.erase k, B l * Real.log (M l (x l)) :=
        sum_congr rfl fun l hl => by rw [hyl t l (ne_of_mem_erase hl)]
      rw [hrest, hyk]
      have := mul_lt_mul_of_pos_left (Real.log_lt_log (hu k) hg) (hB k)
      linarith
    linarith
  · -- no spare supply: take from a holder `i` of `j`
    obtain ⟨i, hi⟩ : ∃ i, 0 < x i j := by
      by_contra hno
      push Not at hno
      have : ∑ l, x l j ≤ 0 := sum_nonpos fun l _ => hno l
      linarith
    have hik : i ≠ k := fun h => by rw [h] at hi; linarith
    set a := x i j with ha
    set d : ι → J → ℝ := fun l m => if l = k then a * u j m else if l = i then -(a * u j m) else 0
    have hyk : ∀ t : ℝ, (x + t • d) k = x k + (t * a) • u j := fun t => by
      funext m; simp only [d, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hyi : ∀ t : ℝ, (x + t • d) i = (1 - t) • x i + t • (x i - a • u j) := fun t => by
      funext m
      simp only [d, ite_eq_right hik, ite_true, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have hyl : ∀ t : ℝ, ∀ l, l ≠ k → l ≠ i → (x + t • d) l = x l := fun t l h1 h2 => by
      funext m; simp [d, h1, h2]
    have hzi : x i - a • u j ∈ C := fun m => by
      simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs with hm
      · subst hm; simp [a]
      · simpa using hx.1 i m
    have hdsum : ∀ m, ∑ l, d l m = 0 := fun m => by
      rw [sum_eq_add_of_mem k i (Finset.mem_univ _) (Finset.mem_univ _) (Ne.symm hik) fun l _ hl => by
        simp [d, hl.1, hl.2]]
      simp [d, hik]
    have hfe : ∀ᶠ t in 𝓝[>] (0 : ℝ), Feas (x + t • d) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      refine ⟨fun l => ?_, fun m => ?_⟩
      · by_cases hl : l = k
        · subst hl; rw [hyk]; exact hpath _ (mul_pos ht.1 hi).le
        · by_cases hl' : l = i
          · subst hl'
            rw [hyi]
            intro m
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h1 := hx.1 l m
            have h2 := hzi m
            nlinarith [ht.1, ht.2]
          · rw [hyl t l hl hl']; exact hx.1 l
      · have : ∑ l, (x + t • d) l m = ∑ l, x l m := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hdsum, mul_zero,
            add_zero]
        rw [this]; exact hx.2 m
    -- the step of size `t a` for `k`
    have hta : Tendsto (fun t : ℝ => t * a) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h : Tendsto (fun t : ℝ => t * a) (𝓝 0) (𝓝 (0 * a)) := tendsto_id.mul_const a
        rw [zero_mul] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos ht hi
    set U := M k (x k) + 1
    set K := 2 * B i * U / (a * B k)
    have hUev : ∀ᶠ t in 𝓝[>] (0 : ℝ), M k (x k + (t * a) • u j) < U := by
      have := (hφc.comp hta) (Iio_mem_nhds (show M k (x k) < U by simp [U]))
      filter_upwards [this] with t ht
      simpa using ht
    have hSev : ∀ᶠ t in 𝓝[>] (0 : ℝ), K < (M k (x k + (t * a) • u j) - M k (x k)) / (t * a) :=
      (hsl.comp hta).eventually (eventually_gt_atTop K)
    obtain ⟨t, ⟨⟨hF, hUt⟩, hSt⟩, ht⟩ :=
      (((hfe.and hUev).and hSev).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    have hta0 : 0 < t * a := mul_pos ht.1 hi
    have hU0 : 0 < U := by simp only [U]; linarith [hu k]
    have hK0 : 0 < K := by simp only [K]; have := hB i; have := hB k; positivity
    set Mk' := M k (x k + (t * a) • u j) with hMk'
    have hS' : K * (t * a) < Mk' - M k (x k) := (lt_div_iff₀ hta0).1 hSt
    have hMk : M k (x k) < Mk' := by nlinarith [mul_pos hK0 hta0]
    have hMk0 : 0 < Mk' := (hu k).trans hMk
    -- gain of `k`
    have hKt : K * (t * a) / U = 2 * B i * t / B k := by
      simp only [K]; field_simp [hi.ne', (hB k).ne', hU0.ne']
    have hgainK : 2 * B i * t < B k * (Real.log Mk' - Real.log (M k (x k))) := by
      have h1 : K * (t * a) / Mk' < (Mk' - M k (x k)) / Mk' := div_lt_div_of_pos_right hS' hMk0
      have h2 : K * (t * a) / U < K * (t * a) / Mk' := div_lt_div_of_pos_left (mul_pos hK0 hta0) hMk0 hUt
      have h3 := log_gain (hu k) hMk0
      rw [hKt] at h2
      have h4 : 2 * B i * t / B k < Real.log Mk' - Real.log (M k (x k)) := by linarith
      rw [div_lt_iff₀ (hB k)] at h4
      linarith
    -- loss of `i`
    have hMi : (1 - t) * M i (x i) ≤ M i ((x + t • d) i) := by
      rw [hyi]
      have h := (hM.conc i).2 (hx.1 i) hzi (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
      have h0 := hM.nonneg i _ hzi
      simp only [smul_eq_mul] at h
      have := mul_nonneg ht.1.le h0
      linarith
    have hMi0 : 0 < (1 - t) * M i (x i) := mul_pos (by linarith [ht.2]) (hu i)
    have hlossI : -(2 * B i * t) ≤ B i * (Real.log (M i ((x + t • d) i)) - Real.log (M i (x i))) := by
      have h1 := Real.log_le_log hMi0 hMi
      rw [Real.log_mul (by linarith [ht.2]) (hu i).ne'] at h1
      have h2 := log_loss ht.1 ht.2
      have := mul_le_mul_of_nonneg_left
        (show -(2 * t) ≤ Real.log (M i ((x + t • d) i)) - Real.log (M i (x i)) by linarith) (hB i).le
      linarith
    have hpos : ∀ l, 0 < M l ((x + t • d) l) := fun l => by
      by_cases hl : l = k
      · subst hl; rw [hyk]; exact hMk0
      · by_cases hl' : l = i
        · subst hl'; exact hMi0.trans_le hMi
        · rw [hyl t l hl hl']; exact hu l
    have hle := hopt _ hF hpos
    have hdiff := hsplit i hik (x + t • d) fun l h1 h2 => hyl t l h1 h2
    rw [hyk] at hdiff
    linarith

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
/-- Euler's identity in the smooth region. -/
theorem euler_loc (hM : CEI M g P) {k : ι} {z : J → ℝ} (hzP : z ∈ P k) :
    ∑ j, g k z j * z j = M k z := by
  obtain ⟨hz, hpos⟩ := hM.PC k z hzP
  have h1 := hM.deriv k z hzP z
  have h2 : HasDerivAt (fun ε : ℝ => (1 + ε) * M k z) (M k z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const (M k z)
  have heq : (fun ε : ℝ => M k (z + ε • z)) =ᶠ[𝓝 0] fun ε => (1 + ε) * M k z := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with ε hε
    rw [show z + ε • z = (1 + ε) • z by rw [add_smul, one_smul]]
    exact hM.hom k z (1 + ε) hz (by linarith [show (-1 : ℝ) < ε from hε])
  exact h1.unique (h2.congr_of_eventuallyEq heq)

variable {B : ι → ℝ} {x : ι → J → ℝ}

omit [DecidableEq ι] [Nonempty ι] in
/-- The objective along a direction moves only through the households whose holdings move. -/
lemma line_deriv (hM : CEI M g P) (_hx : Feas x) (hu : ∀ k, 0 < M k (x k)) (hin : ∀ k, x k ∈ P k) (d : ι → J → ℝ) :
    HasDerivAt (fun ε : ℝ => F B M (x + ε • d)) (∑ k, B k * ((∑ j, g k (x k) j * d k j) / M k (x k))) 0 := by
  unfold F
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := (hM.deriv k (x k) (hin k) (d k)).log (by simpa using (hu k).ne')
  have h' : HasDerivAt (fun ε : ℝ => M k ((x + ε • d) k)) (∑ j, g k (x k) j * d k j) 0 := by
    simpa [Pi.add_apply, Pi.smul_apply] using hM.deriv k (x k) (hin k) (d k)
  simpa [div_eq_mul_inv] using (h'.log (by simpa using (hu k).ne')).const_mul (B k)

omit [DecidableEq ι] [Nonempty ι] in
/-- Values stay positive for small steps. -/
lemma pos_near (hM : CEI M g P) (_hx : Feas x) (hu : ∀ k, 0 < M k (x k)) (hin : ∀ k, x k ∈ P k) (d : ι → J → ℝ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ k, 0 < M k ((x + ε • d) k) := by
  refine eventually_all.2 fun k => ?_
  have hc := (hM.deriv k (x k) (hin k) (d k)).continuousAt
  have : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < M k (x k + ε • d k) :=
    hc.eventually (lt_mem_nhds (by simpa using hu k))
  simpa [Pi.add_apply, Pi.smul_apply] using this

omit [Nonempty ι] in
/-- (iii a) A holder of `j` has the highest weighted marginal value of `j`. -/
theorem transfer (hM : CEI M g P) (_hB : ∀ k, 0 < B k) (hx : Feas x) (hu : ∀ k, 0 < M k (x k))
    (hin : ∀ k, x k ∈ P k)
    (hopt : ∀ y, Feas y → (∀ k, 0 < M k (y k)) → F B M y ≤ F B M x) {k k' : ι} {j : J}
    (hkj : 0 < x k j) : B k' * g k' (x k') j / M k' (x k') ≤ B k * g k (x k) j / M k (x k) := by
  by_cases hkk : k' = k
  · subst hkk; exact le_rfl
  set d := e k' j - e k j
  have hfe : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Feas (x + ε • d) := by
    filter_upwards [Ioo_mem_nhdsGT hkj] with ε hε
    refine ⟨fun i l => ?_, fun l => ?_⟩
    · show 0 ≤ x i l + ε * (e k' j i l - e k j i l)
      have hε0 := hε.1
      unfold e
      by_cases h1 : i = k' ∧ l = j <;> by_cases h2 : i = k ∧ l = j
      · exact absurd (h1.1.symm.trans h2.1) hkk
      · rw [ite_eq_left h1, ite_eq_right h2]; nlinarith [hx.1 i l]
      · rw [ite_eq_right h1, ite_eq_left h2]; obtain ⟨rfl, rfl⟩ := h2; linarith [hε.2]
      · rw [ite_eq_right h1, ite_eq_right h2]; nlinarith [hx.1 i l]
    · have : ∑ i, (x + ε • d) i l = ∑ i, x i l := by
        simp only [d, e, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
          sum_sub_distrib]
        by_cases hl : l = j
        · subst hl; simp [sum_ite_eq']
        · simp [hl]
      rw [this]; exact hx.2 l
  have h := deriv_nonpos (line_deriv (B := B) hM hx hu hin d) (by
    filter_upwards [hfe, nhdsWithin_le_nhds (pos_near hM hx hu hin d)] with ε h1 h2
    simpa using hopt _ h1 h2)
  have hdk : ∀ i, ∑ l, g i (x i) l * d i l =
      (if i = k' then g k' (x k') j else 0) - (if i = k then g k (x k) j else 0) := fun i => by
    have he : ∀ k0, ∑ l, g i (x i) l * e k0 j i l = if i = k0 then g k0 (x k0) j else 0 := fun k0 => by
      by_cases hi : i = k0
      · subst hi; simp [e]
      · simp [e, hi]
    show ∑ l, g i (x i) l * (e k' j - e k j) i l = _
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, he]
  have hsum : ∑ i, B i * ((∑ l, g i (x i) l * d i l) / M i (x i)) =
      B k' * g k' (x k') j / M k' (x k') - B k * g k (x k) j / M k (x k) := by
    simp only [hdk, sub_div, mul_sub, sum_sub_distrib, ite_div, zero_div, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [hsum] at h
  linarith

omit [Nonempty ι] in
/-- (iii b) An issue with spare supply has zero marginal value for everyone. -/
theorem unsold (hM : CEI M g P) (hB : ∀ k, 0 < B k) (hx : Feas x) (hu : ∀ k, 0 < M k (x k))
    (hin : ∀ k, x k ∈ P k)
    (hopt : ∀ y, Feas y → (∀ k, 0 < M k (y k)) → F B M y ≤ F B M x) {j : J} (hj : ∑ k, x k j < 1)
    (k : ι) : g k (x k) j = 0 := by
  have hfe : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Feas (x + ε • e k j) := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hj)] with ε hε
    refine ⟨fun i l => ?_, fun l => ?_⟩
    · simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> nlinarith [hx.1 i l, hε.1]
    · simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib]
      by_cases hl : l = j
      · subst hl; simp only [and_true, mul_ite, mul_one, mul_zero, sum_ite_eq', Finset.mem_univ, ite_true]
        linarith [hε.2]
      · simp only [hl, and_false, ite_false, mul_zero, sum_const_zero, add_zero]; exact hx.2 l
  have h := deriv_nonpos (line_deriv (B := B) hM hx hu hin (e k j)) (by
    filter_upwards [hfe, nhdsWithin_le_nhds (pos_near hM hx hu hin (e k j))] with ε h1 h2
    simpa using hopt _ h1 h2)
  have hdk : ∀ i, ∑ l, g i (x i) l * e k j i l = if i = k then g k (x k) j else 0 := fun i => by
    by_cases hi : i = k
    · subst hi; simp [e]
    · simp [e, hi]
  simp only [hdk, mul_ite, mul_zero, ite_div, zero_div, sum_ite_eq', Finset.mem_univ, ite_true] at h
  have h0 : 0 ≤ B k * (g k (x k) j / M k (x k)) :=
    mul_nonneg (hB k).le (div_nonneg (hM.gnn k _ j (hin k)) (hu k).le)
  have : B k * (g k (x k) j / M k (x k)) = 0 := le_antisymm (by simpa [mul_div_assoc] using h) h0
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 (hB k).ne'
  · rcases div_eq_zero_iff.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 (hu k).ne'

/-- (iv) The equilibrium of the mixed market. -/
theorem equilibrium (hM : CEI M g P) (hB : ∀ k, 0 < B k)
    (hvalued : ∀ j, ∀ x : ι → J → ℝ, Feas x → (∀ k, x k ∈ P k) → ∃ k, 0 < g k (x k) j) :
    ∃ x, Feas x ∧ (∀ j, ∑ k, x k j = 1) ∧ (∀ j, 0 < q B M g x j) ∧
      (∀ k, ∑ j, q B M g x j * x k j = B k) ∧
      ∀ k, ∀ z ∈ C, ∑ j, q B M g x j * z j ≤ B k → M k z ≤ M k (x k) := by
  obtain ⟨x, hx, hu, hopt⟩ := eg_exists_of hM.cont hM.hom hM.one hB
  have hin := max_inP hM hB hx hu hopt
  have hclear : ∀ j, ∑ k, x k j = 1 := fun j => by
    by_contra hne
    obtain ⟨k, hk⟩ := hvalued j x hx hin
    have := unsold hM hB hx hu hin hopt (lt_of_le_of_ne (hx.2 j) hne) k
    linarith
  have hqpos : ∀ j, 0 < q B M g x j := fun j => by
    obtain ⟨k, hk⟩ := hvalued j x hx hin
    exact (div_pos (mul_pos (hB k) hk) (hu k)).trans_le
      (le_sup' (fun k => B k * g k (x k) j / M k (x k)) (Finset.mem_univ k))
  have hqeq : ∀ k j, 0 < x k j → q B M g x j = B k * g k (x k) j / M k (x k) := fun k j hkj =>
    le_antisymm (sup'_le _ _ fun k' _ => transfer hM hB hx hu hin hopt hkj)
      (le_sup' (fun k => B k * g k (x k) j / M k (x k)) (Finset.mem_univ k))
  have hle : ∀ k j, g k (x k) j ≤ M k (x k) / B k * q B M g x j := fun k j => by
    have := le_sup' (fun k => B k * g k (x k) j / M k (x k)) (Finset.mem_univ k)
    change B k * g k (x k) j / M k (x k) ≤ q B M g x j at this
    rw [div_le_iff₀ (hu k)] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (hB k)]
    linarith
  refine ⟨x, hx, hclear, hqpos, fun k => ?_, fun k z hz hbud => ?_⟩
  · have : ∀ j, q B M g x j * x k j = B k / M k (x k) * (g k (x k) j * x k j) := fun j => by
      rcases (hx.1 k j).lt_or_eq with h | h
      · rw [hqeq k j h]; ring
      · rw [← h]; simp
    simp only [this, ← mul_sum, euler_loc hM (hin k)]
    field_simp [(hu k).ne']
  · have hs := hM.sup k (x k) (hin k) z hz
    have he := euler_loc hM (hin k)
    have hgz : ∑ j, g k (x k) j * (z j - x k j) = ∑ j, g k (x k) j * z j - M k (x k) := by
      rw [← he, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    have hgz2 : ∑ j, g k (x k) j * z j ≤ M k (x k) / B k * ∑ j, q B M g x j * z j := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => by
        have := mul_le_mul_of_nonneg_right (hle k j) (hz j)
        linarith [show M k (x k) / B k * q B M g x j * z j = M k (x k) / B k * (q B M g x j * z j) by ring]
    have hfin : M k (x k) / B k * ∑ j, q B M g x j * z j ≤ M k (x k) := by
      calc M k (x k) / B k * ∑ j, q B M g x j * z j ≤ M k (x k) / B k * B k :=
            mul_le_mul_of_nonneg_left hbud (div_nonneg (hu k).le (hB k).le)
        _ = M k (x k) := by field_simp [(hB k).ne']
    linarith

end InadaFisher

end

#print axioms InadaFisher.max_inP
#print axioms InadaFisher.equilibrium
