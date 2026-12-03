import RandomShares

/-! Stage 607 (draft): ownership shares under random returns WITH new contributions.

Stage 531 lets shares evolve by `x' h = (x h · g h + e h) / ∑_k (x k · g k + e k)`; stage 605 treats random i.i.d.
returns with no contributions (`e = 0`) and leaves `e > 0` open. Here:

(i)   `floor`: a household that contributes `e h > 0` keeps, every period and on every path, a share of at least
      `e h / (∑_k g k + ∑_k e k)`: contributors are never squeezed out, whatever the returns.
(ii)  `ratio_le`: a household `k` that contributes nothing loses ground against any household `h` at least as fast as
      without contributions: `x' k / x' h ≤ (x k / x h) · (g k / g h)`.
(iii) `ratio_zero_ae`: if `k` never contributes and `h`'s expected log return is strictly larger, then `x k / x h → 0`
      almost surely, whatever `h` (and anyone else) contributes. Proof: (ii) bounds the ratio by the no-contribution
      ratio of stage 605, which tends to zero almost surely.

So with contributions the fate of a household splits: a contributor keeps a positive floor; a pure holder vanishes
against any household with a higher expected log return. Still OPEN: the long-run distribution of shares among
contributors (a Markov chain on the simplex; existence and uniqueness of a stationary law are not shown).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace RandomContrib
open ShareDynamics

variable {Hh : Type*} [Fintype Hh]

/-- (i) A contributor's share has a floor. -/
theorem floor {x g e : Hh → ℝ} (hx : ∀ h, 0 ≤ x h) (hx1 : ∑ k, x k = 1) (hg : ∀ h, 0 ≤ g h)
    (he : ∀ h, 0 ≤ e h) {h : Hh} (heh : 0 < e h) :
    e h / (∑ k, g k + ∑ k, e k) ≤ next x g e h := by
  have hxk : ∀ k, x k ≤ 1 := fun k => by
    rw [← hx1]; exact single_le_sum (fun j _ => hx j) (mem_univ k)
  have hsum : ∑ k, raw x g e k ≤ ∑ k, g k + ∑ k, e k := by
    unfold raw
    rw [sum_add_distrib]
    have : ∑ k, x k * g k ≤ ∑ k, g k :=
      sum_le_sum fun k _ => by nlinarith [hxk k, hx k, hg k]
    linarith
  have hrh : e h ≤ raw x g e h := by unfold raw; nlinarith [hx h, hg h]
  have hpos : 0 < ∑ k, raw x g e k :=
    lt_of_lt_of_le heh (hrh.trans (single_le_sum (fun k _ => raw_nonneg hx hg he k) (mem_univ h)))
  unfold next
  calc e h / (∑ k, g k + ∑ k, e k) ≤ e h / ∑ k, raw x g e k :=
        div_le_div_of_nonneg_left heh.le hpos hsum
    _ ≤ raw x g e h / ∑ k, raw x g e k := div_le_div_of_nonneg_right hrh hpos.le

/-- (ii) A non-contributor falls behind at least as fast as without contributions. -/
theorem ratio_le {x g e : Hh → ℝ} (hx : ∀ h, 0 ≤ x h) (hg : ∀ h, 0 ≤ g h) (he : ∀ h, 0 ≤ e h)
    {h k : Hh} (hxh : 0 < x h) (hgh : 0 < g h) (hek : e k = 0) :
    next x g e k / next x g e h ≤ x k / x h * (g k / g h) := by
  have hrh : 0 < raw x g e h := by unfold raw; nlinarith [he h, mul_pos hxh hgh]
  have hS : 0 < ∑ j, raw x g e j :=
    lt_of_lt_of_le hrh (single_le_sum (fun j _ => raw_nonneg hx hg he j) (mem_univ h))
  have e1 : next x g e k / next x g e h = raw x g e k / raw x g e h := by
    unfold next; field_simp
  rw [e1]
  unfold raw
  rw [hek, add_zero]
  have hxg : 0 < x h * g h := mul_pos hxh hgh
  rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith [he h]) hxg]
  have : 0 ≤ x k * g k := mul_nonneg (hx k) (hg k)
  nlinarith [he h]

variable {Sx : Type*} [Fintype Sx] [MeasurableSpace Sx] [MeasurableSingletonClass Sx]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The no-contribution comparison path. -/
def cmp (x0 : Hh → ℝ) (g : Hh → Sx → ℝ) (ω : ℕ → Sx) (n : ℕ) (j : Hh) : ℝ :=
  x0 j * ∏ i ∈ range n, g j (ω i)

/-- (iii) A non-contributor vanishes against any household with a higher expected log return, almost surely. -/
theorem ratio_zero_ae {q : Sx → ℝ} {g : Hh → Sx → ℝ} (hg : ∀ h s, 0 < g h s) {h k : Hh}
    (hgap : ∑ s, q s * Real.log (g k s) < ∑ s, q s * Real.log (g h s))
    {ω : ℕ → Ω → Sx} (hm : ∀ i, Measurable (ω i))
    (hind : Pairwise fun i j => IndepFun (ω i) (ω j) μ)
    (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ) (hlaw : ∀ s, μ.real (ω 0 ⁻¹' {s}) = q s)
    {e : ℕ → Hh → ℝ} (he : ∀ t j, 0 ≤ e t j) (hek : ∀ t, e t k = 0)
    {x : Ω → ℕ → Hh → ℝ} (hx : ∀ y t j, 0 ≤ x y t j) (hxh : ∀ y t, 0 < x y t h)
    (hnext : ∀ y t, x y (t + 1) = next (x y t) (fun j => g j (ω t y)) (e t))
    (hx0 : ∀ y, 0 < x y 0 k) :
    ∀ᵐ y ∂μ, Tendsto (fun n => x y n k / x y n h) atTop (𝓝 0) := by
  -- the comparison path: positive coordinates and the exact no-contribution ratio step
  let c : Ω → ℕ → Hh → ℝ := fun y n j =>
    cmp (fun j => if j = h ∨ j = k then x y 0 j else 1) g (fun i => ω i y) n j
  have hc : ∀ y t j, 0 < c y t j := fun y t j => by
    refine mul_pos ?_ (prod_pos fun i _ => hg j _)
    dsimp only
    split_ifs with hj
    · rcases hj with rfl | rfl
      · exact hxh y 0
      · exact hx0 y
    · exact one_pos
  have hcstep : ∀ y t, c y (t + 1) h / c y (t + 1) k
      = c y t h / c y t k * (g h (ω t y) / g k (ω t y)) := fun y t => by
    simp only [c, cmp, prod_range_succ]
    have h1 := hc y t h
    have h2 := hc y t k
    simp only [c, cmp] at h1 h2
    field_simp [(hg k (ω t y)).ne'] <;> ring
  have hlim := RandomShares.ratio_zero_ae hg hgap hm hind hid hlaw hc hcstep
  filter_upwards [hlim] with y hy
  -- squeeze: 0 ≤ x k / x h ≤ c k / c h
  have hle : ∀ n, x y n k / x y n h ≤ c y n k / c y n h := by
    intro n
    induction n with
    | zero =>
      simp only [c, cmp, range_zero, prod_empty, mul_one, true_or, or_true, if_true]
      exact le_refl _
    | succ n ih =>
      rw [hnext y n]
      refine (ratio_le (hx y n) (fun j => (hg j _).le) (he n) (hxh y n) (hg h _) (hek n)).trans ?_
      have hstep' : c y (n + 1) k / c y (n + 1) h = c y n k / c y n h * (g k (ω n y) / g h (ω n y)) := by
        simp only [c, cmp, prod_range_succ]
        have h1 := hc y n h
        have h2 := hc y n k
        simp only [c, cmp] at h1 h2
        field_simp [(hg h (ω n y)).ne'] <;> ring
      rw [hstep']
      exact mul_le_mul_of_nonneg_right ih (div_nonneg (hg k _).le (hg h _).le)
  have hnn : ∀ n, 0 ≤ x y n k / x y n h := fun n => div_nonneg (hx y n k) (hxh y n).le
  exact squeeze_zero hnn hle hy

end RandomContrib

end

#print axioms RandomContrib.floor
#print axioms RandomContrib.ratio_le
#print axioms RandomContrib.ratio_zero_ae
