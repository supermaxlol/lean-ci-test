import KnifeErgodic
import RandomContrib

/-! Stage 638 (draft): ownership shares under DEPENDENT (stationary ergodic) random returns.

Stages 605 and 607 drew the state of each period independently from a fixed law. Here the state sequence
`y : ℕ → Sx` has ANY shift-ergodic law `ν`: Markov regimes, persistent booms and busts, long memory, all allowed.
Household `h`'s return factor in state `s` is `g h s > 0`; its long-run log return is `ℓ h = ∫ log g h (y 0) dν`
(the stationary mean).

(i)   `log_sum_atTop`: if `ℓ h > ℓ k`, the summed log return ratio `∑_{i<n} [log g h (y i) − log g k (y i)] → ∞`
      for `ν`-a.e. path (635's ergodic average replaces the strong law).
(ii)  `ratio_zero_ae`: no contributions; then `x k / x h → 0` a.s.
(iii) `share_one_ae`: a unique largest `ℓ` takes the whole share a.s.
(iv)  `contrib_ratio_zero_ae`: new contributions by anyone except `k` (607's model, stage 531 `next`): a
      non-contributor with lower `ℓ` still vanishes against `h`, a.s. (607's squeeze with the ergodic comparison path).
607's `floor` (contributors are never squeezed out) holds on every path and needs no probability at all.

So 605/607's convergence results hold verbatim for dependent returns; the criterion remains the long-run
expected LOG return. Closes "Convergence of 605/607 under non-i.i.d. returns needs an ergodic theorem".
Not claimed: the stationary law of shares among contributors under dependent returns (619 covers i.i.d. windows).
Status: PROVED ON PAPER (given 634/635), Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open MeasureTheory Filter Topology Finset

namespace ErgodicShares

variable {Hh Sx : Type*} [Fintype Hh] [Fintype Sx] [MeasurableSpace Sx] [MeasurableSingletonClass Sx]
variable {ν : Measure (ℕ → Sx)} [IsProbabilityMeasure ν]

/-- The left shift on state paths. -/
def shift (y : ℕ → Sx) : ℕ → Sx := fun i => y (i + 1)

omit [Fintype Sx] [MeasurableSpace Sx] [MeasurableSingletonClass Sx] in
lemma shift_iter (i : ℕ) (y : ℕ → Sx) : shift^[i] y 0 = y i := by
  induction i generalizing y with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [shift]

/-- Any function of the current state is integrable (finitely many states). -/
lemma integrable_state (φ : Sx → ℝ) : Integrable (fun y : ℕ → Sx => φ (y 0)) ν := by
  have hφ : Measurable φ := measurable_of_countable _
  have h0 : Measurable (fun y : ℕ → Sx => y 0) := measurable_pi_apply 0
  exact (integrable_map_measure hφ.aestronglyMeasurable h0.aemeasurable).1 Integrable.of_finite

omit [Fintype Hh] in
/-- The mean log return ratio is the difference of long-run log returns. -/
lemma mean_d (g : Hh → Sx → ℝ) (h k : Hh) :
    ∫ y, RandomShares.d g h k (y 0) ∂ν =
      ∫ y, Real.log (g h (y 0)) ∂ν - ∫ y, Real.log (g k (y 0)) ∂ν := by
  unfold RandomShares.d
  exact integral_sub (integrable_state (fun s => Real.log (g h s)))
    (integrable_state (fun s => Real.log (g k s)))

omit [Fintype Hh] in
/-- (i) The summed log return ratio diverges along a.e. path. -/
theorem log_sum_atTop (hν : Ergodic shift ν) {g : Hh → Sx → ℝ} {h k : Hh}
    (hgap : ∫ y, Real.log (g k (y 0)) ∂ν < ∫ y, Real.log (g h (y 0)) ∂ν) :
    ∀ᵐ y ∂ν, Tendsto (fun n => ∑ i ∈ range n, RandomShares.d g h k (y i)) atTop atTop := by
  have hpos : 0 < ∫ y, RandomShares.d g h k (y 0) ∂ν := by rw [mean_d]; linarith
  filter_upwards [KnifeErgodic.ergodic_average hν (integrable_state (RandomShares.d g h k))] with y hy
  refine SelectionAS.sum_atTop hpos (hy.congr fun n => ?_)
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div]
  congr 1
  exact sum_congr rfl fun i _ => by rw [shift_iter]

omit [Fintype Hh] in
/-- (ii) No contributions: the lower long-run log return vanishes relative to the higher, a.s. -/
theorem ratio_zero_ae (hν : Ergodic shift ν) {g : Hh → Sx → ℝ} (hg : ∀ h s, 0 < g h s) {h k : Hh}
    (hgap : ∫ y, Real.log (g k (y 0)) ∂ν < ∫ y, Real.log (g h (y 0)) ∂ν)
    {x : (ℕ → Sx) → ℕ → Hh → ℝ} (hx : ∀ y t h, 0 < x y t h)
    (hstep : ∀ y t, x y (t + 1) h / x y (t + 1) k = x y t h / x y t k * (g h (y t) / g k (y t))) :
    ∀ᵐ y ∂ν, Tendsto (fun n => x y n k / x y n h) atTop (𝓝 0) := by
  filter_upwards [log_sum_atTop hν hgap] with y hsum
  have hlog : Tendsto (fun n => Real.log (x y n h / x y n k)) atTop atTop :=
    (tendsto_atTop_add_const_left _ _ hsum).congr fun n =>
      (RandomShares.log_ratio_sum hg (hx y) (ω := y) (hstep y) n).symm
  have hrat : Tendsto (fun n => x y n h / x y n k) atTop atTop := by
    refine (Real.tendsto_exp_atTop.comp hlog).congr fun n => ?_
    simp only [Function.comp]
    exact Real.exp_log (div_pos (hx y n h) (hx y n k))
  refine (tendsto_inv_atTop_zero.comp hrat).congr fun n => ?_
  simp only [Function.comp, inv_div]

/-- (iii) A unique largest long-run log return takes the whole share, a.s. -/
theorem share_one_ae (hν : Ergodic shift ν) {g : Hh → Sx → ℝ} (hg : ∀ h s, 0 < g h s) {h : Hh}
    (hgap : ∀ k, k ≠ h → ∫ y, Real.log (g k (y 0)) ∂ν < ∫ y, Real.log (g h (y 0)) ∂ν)
    {x : (ℕ → Sx) → ℕ → Hh → ℝ} (hx : ∀ y t h, 0 < x y t h)
    (hstep : ∀ y t k, x y (t + 1) h / x y (t + 1) k = x y t h / x y t k * (g h (y t) / g k (y t))) :
    ∀ᵐ y ∂ν, Tendsto (fun n => x y n h / ∑ k, x y n k) atTop (𝓝 1) := by
  have hall : ∀ᵐ y ∂ν, ∀ k, k ≠ h → Tendsto (fun n => x y n k / x y n h) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro k
    by_cases hk : k = h
    · exact Eventually.of_forall fun _ hc => absurd hk hc
    · filter_upwards [ratio_zero_ae hν hg (hgap k hk) hx (fun y t => hstep y t k)] with y hy
      exact fun _ => hy
  filter_upwards [hall] with y hy
  have hlim : Tendsto (fun n => ∑ k, x y n k / x y n h) atTop
      (𝓝 (∑ k, if k = h then (1 : ℝ) else 0)) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    by_cases hk : k = h
    · subst hk
      simp only
      exact tendsto_const_nhds.congr fun n => (div_self (hx y n k).ne').symm
    · simp only [ite_eq_right hk]
      exact hy k hk
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hlim
  have := (tendsto_inv₀ (one_ne_zero (α := ℝ))).comp hlim
  rw [inv_one] at this
  refine this.congr fun n => ?_
  simp only [Function.comp]
  rw [← Finset.sum_div, inv_div]

/-- (iv) With contributions by others: a non-contributor with lower long-run log return vanishes, a.s. -/
theorem contrib_ratio_zero_ae (hν : Ergodic shift ν) {g : Hh → Sx → ℝ} (hg : ∀ h s, 0 < g h s)
    {h k : Hh} (hgap : ∫ y, Real.log (g k (y 0)) ∂ν < ∫ y, Real.log (g h (y 0)) ∂ν)
    {e : ℕ → Hh → ℝ} (he : ∀ t j, 0 ≤ e t j) (hek : ∀ t, e t k = 0)
    {x : (ℕ → Sx) → ℕ → Hh → ℝ} (hx : ∀ y t j, 0 ≤ x y t j) (hxh : ∀ y t, 0 < x y t h)
    (hnext : ∀ y t, x y (t + 1) = ShareDynamics.next (x y t) (fun j => g j (y t)) (e t))
    (hx0 : ∀ y, 0 < x y 0 k) :
    ∀ᵐ y ∂ν, Tendsto (fun n => x y n k / x y n h) atTop (𝓝 0) := by
  let c : (ℕ → Sx) → ℕ → Hh → ℝ := fun y n j =>
    RandomContrib.cmp (fun j => if j = h ∨ j = k then x y 0 j else 1) g y n j
  have hc : ∀ y t j, 0 < c y t j := fun y t j => by
    refine mul_pos ?_ (prod_pos fun i _ => hg j _)
    dsimp only
    split_ifs with hj
    · rcases hj with rfl | rfl
      · exact hxh y 0
      · exact hx0 y
    · exact one_pos
  have hcstep : ∀ y t, c y (t + 1) h / c y (t + 1) k = c y t h / c y t k * (g h (y t) / g k (y t)) :=
    fun y t => by
      simp only [c, RandomContrib.cmp, prod_range_succ]
      have h1 := hc y t h
      have h2 := hc y t k
      simp only [c, RandomContrib.cmp] at h1 h2
      field_simp [(hg k (y t)).ne']
  have hlim := ratio_zero_ae hν hg hgap hc hcstep
  filter_upwards [hlim] with y hy
  have hle : ∀ n, x y n k / x y n h ≤ c y n k / c y n h := by
    intro n
    induction n with
    | zero =>
      simp only [c, RandomContrib.cmp, range_zero, prod_empty, mul_one, true_or, or_true, ite_true]
      exact le_refl _
    | succ n ih =>
      rw [hnext y n]
      refine (RandomContrib.ratio_le (hx y n) (fun j => (hg j _).le) (he n) (hxh y n) (hg h _)
        (hek n)).trans ?_
      have hstep' : c y (n + 1) k / c y (n + 1) h = c y n k / c y n h * (g k (y n) / g h (y n)) := by
        simp only [c, RandomContrib.cmp, prod_range_succ]
        have h1 := hc y n h
        have h2 := hc y n k
        simp only [c, RandomContrib.cmp] at h1 h2
        field_simp [(hg h (y n)).ne']
      rw [hstep']
      exact mul_le_mul_of_nonneg_right ih (div_nonneg (hg k _).le (hg h _).le)
  have hnn : ∀ n, 0 ≤ x y n k / x y n h := fun n => div_nonneg (hx y n k) (hxh y n).le
  exact squeeze_zero hnn hle hy

end ErgodicShares

end

#print axioms ErgodicShares.log_sum_atTop
#print axioms ErgodicShares.share_one_ae
#print axioms ErgodicShares.contrib_ratio_zero_ae
