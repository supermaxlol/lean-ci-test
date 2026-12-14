import EZHorizonHist

/-! Stage 693 (draft): existence of the best portfolio for a weighted certainty equivalent (677 open item).

676/677 take as given a best certainty equivalent per unit spent: `m` and `z*` with `q·z* = 1`, `M z* = m`, and
`M z ≤ m · q·z` for every `z ≥ 0`. Here they are derived.

(i)   `budget_compact`: with positive prices, the budget set `{z ≥ 0, q·z = 1}` is compact.
(ii)  `best_exists`: if `M` is continuous on `z ≥ 0`, homogeneous of degree one, and positive somewhere on the
      budget set, a best portfolio `z*` exists, `m = M z* > 0`, and `M z ≤ m · q·z` for EVERY `z ≥ 0`
      (homogeneity extends the bound off the budget set; at `z = 0` it holds because `M 0 = 0`).
(iii) `best_weighted`: the weighted certainty equivalent of 677, `z ↦ G(a · Rz)`, qualifies whenever `G` is continuous
      and homogeneous on nonnegative vectors and positive on positive ones, the weights `a` are positive and some
      asset pays in every state. So 677's step holds with no assumption on `m`: `hist_value`.

Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Finset Set

namespace EZBest
open EISPlan EISBox EZHorizon EZHorizonHist

variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S]

/-- The budget set at unit spending. -/
def Bud (q : J → ℝ) : Set (J → ℝ) := {z | (∀ j, 0 ≤ z j) ∧ ∑ j, q j * z j = 1}

omit [DecidableEq J] in
/-- (i) The budget set is compact. -/
theorem budget_compact {q : J → ℝ} (hq : ∀ j, 0 < q j) : IsCompact (Bud q) := by
  have hsub : Bud q ⊆ Icc (0 : J → ℝ) (fun j => 1 / q j) := by
    intro z hz
    refine ⟨fun j => hz.1 j, fun j => ?_⟩
    have h1 : q j * z j ≤ ∑ k, q k * z k :=
      single_le_sum (f := fun k => q k * z k) (fun k _ => mul_nonneg (hq k).le (hz.1 k)) (Finset.mem_univ j)
    rw [hz.2] at h1
    show z j ≤ 1 / q j
    rw [le_div_iff₀ (hq j)]; linarith
  have hcl : IsClosed (Bud q) := by
    have : Bud q = (⋂ j, {z : J → ℝ | 0 ≤ z j}) ∩ {z | ∑ j, q j * z j = 1} := by
      ext z; simp [Bud]
    rw [this]
    refine IsClosed.inter (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)) ?_
    exact isClosed_eq (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
      continuous_const
  exact (isCompact_Icc).of_isClosed_subset hcl hsub

omit [Fintype J] [DecidableEq J] in
/-- A homogeneous function vanishes at zero. -/
lemma hom_zero {M : (J → ℝ) → ℝ}
    (hhom : ∀ (z : J → ℝ) (t : ℝ), (∀ j, 0 ≤ z j) → 0 < t → M (t • z) = t * M z) : M 0 = 0 := by
  have h := hhom 0 2 (fun _ => le_rfl) two_pos
  rw [smul_zero] at h
  linarith

omit [DecidableEq J] in
/-- (ii) A best portfolio exists and bounds every portfolio. -/
theorem best_exists {M : (J → ℝ) → ℝ} {q : J → ℝ} (hq : ∀ j, 0 < q j)
    (hcont : ContinuousOn M {z | ∀ j, 0 ≤ z j})
    (hhom : ∀ (z : J → ℝ) (t : ℝ), (∀ j, 0 ≤ z j) → 0 < t → M (t • z) = t * M z)
    (hpos : ∃ z0 ∈ Bud q, 0 < M z0) :
    ∃ zs : J → ℝ, (∀ j, 0 ≤ zs j) ∧ ∑ j, q j * zs j = 1 ∧ 0 < M zs ∧
      ∀ z : J → ℝ, (∀ j, 0 ≤ z j) → M z ≤ M zs * ∑ j, q j * z j := by
  obtain ⟨z0, hz0, hM0⟩ := hpos
  obtain ⟨zs, hzs, hmax⟩ := (budget_compact hq).exists_isMaxOn ⟨z0, hz0⟩
    (hcont.mono fun z hz => hz.1)
  have hms : 0 < M zs := lt_of_lt_of_le hM0 (hmax hz0)
  refine ⟨zs, hzs.1, hzs.2, hms, fun z hz => ?_⟩
  set t := ∑ j, q j * z j with ht
  have ht0 : 0 ≤ t := sum_nonneg fun j _ => mul_nonneg (hq j).le (hz j)
  rcases eq_or_lt_of_le ht0 with h0 | hpos
  · -- `q·z = 0` forces `z = 0`
    have hz0' : z = 0 := by
      funext j
      have hall := (sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hq k).le (hz k)).1 h0.symm j
        (Finset.mem_univ j)
      rcases mul_eq_zero.1 hall with h | h
      · exact absurd h (hq j).ne'
      · exact h
    rw [hz0', hom_zero hhom, ← h0, mul_zero]
  · have hz' : t⁻¹ • z ∈ Bud q := by
      refine ⟨fun j => ?_, ?_⟩
      · show 0 ≤ t⁻¹ * z j; exact mul_nonneg (inv_nonneg.2 ht0) (hz j)
      · show ∑ j, q j * (t⁻¹ * z j) = 1
        have hsum : ∑ j, q j * (t⁻¹ * z j) = t⁻¹ * t := by
          rw [ht, mul_sum]; exact sum_congr rfl fun j _ => by ring
        rw [hsum]
        exact inv_mul_cancel₀ hpos.ne'
    have hle : M (t⁻¹ • z) ≤ M zs := hmax hz'
    have heq : M z = t * M (t⁻¹ • z) := by
      rw [← hhom _ t hz'.1 hpos, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    rw [heq, mul_comm (M zs)]
    exact mul_le_mul_of_nonneg_left hle ht0

omit [Fintype S] in
/-- (iii) The weighted certainty equivalent of 677 qualifies. -/
theorem best_weighted {G : (S → ℝ) → ℝ} {a : S → ℝ} {R : S → J → ℝ} {q : J → ℝ}
    (hq : ∀ j, 0 < q j) (hGc : ContinuousOn G {v | ∀ s, 0 ≤ v s})
    (hG : ∀ (v : S → ℝ) (t : ℝ), (∀ s, 0 ≤ v s) → 0 < t → G (t • v) = t * G v)
    (hGpos : ∀ v : S → ℝ, (∀ s, 0 < v s) → 0 < G v)
    (ha : ∀ s, 0 < a s) (hR : ∀ s j, 0 ≤ R s j) {j0 : J} (hj0 : ∀ s, 0 < R s j0) :
    ∃ zs : J → ℝ, (∀ j, 0 ≤ zs j) ∧ ∑ j, q j * zs j = 1 ∧ 0 < Mt G a R zs ∧
      ∀ z : J → ℝ, (∀ j, 0 ≤ z j) → Mt G a R z ≤ Mt G a R zs * ∑ j, q j * z j := by
  have hlin : Continuous fun z : J → ℝ => fun s => a s * pay R z s :=
    continuous_pi fun s => continuous_const.mul
      (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
  have hcont : ContinuousOn (Mt G a R) {z | ∀ j, 0 ≤ z j} := by
    unfold Mt
    refine hGc.comp hlin.continuousOn fun z hz s => ?_
    exact mul_nonneg (ha s).le (sum_nonneg fun j _ => mul_nonneg (hR s j) (hz j))
  -- the portfolio holding only `j0`
  let z0 : J → ℝ := fun j => if j = j0 then 1 / q j0 else 0
  have hz0 : z0 ∈ Bud q := by
    refine ⟨fun j => ?_, ?_⟩
    · show 0 ≤ (if j = j0 then 1 / q j0 else 0)
      split_ifs
      · exact (one_div_pos.2 (hq j0)).le
      · exact le_rfl
    · show ∑ j, q j * (if j = j0 then 1 / q j0 else 0) = 1
      rw [sum_eq_single j0 (fun j _ hj => by rw [ite_eq_right hj, mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
        ite_eq_left rfl]
      field_simp [(hq j0).ne']
  have hM0 : 0 < Mt G a R z0 := by
    unfold Mt
    refine hGpos _ fun s => mul_pos (ha s) ?_
    show 0 < ∑ j, R s j * z0 j
    rw [sum_eq_single j0 (fun j _ hj => by simp [z0, hj]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [z0, ite_eq_left rfl]
    exact mul_pos (hj0 s) (one_div_pos.2 (hq j0))
  exact best_exists hq hcont (Mt_hom hG (fun s => (ha s).le) hR) ⟨z0, hz0, hM0⟩

omit [Fintype S] in
/-- (iii) 677's step with the best value derived, not assumed. -/
theorem hist_value {ρ β A y : ℝ} (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) (hβ : 0 < β) (hA : 0 < A) (hy : 0 < y)
    {G : (S → ℝ) → ℝ} {a : S → ℝ} {R : S → J → ℝ} {q : J → ℝ}
    (hq : ∀ j, 0 < q j) (hGc : ContinuousOn G {v | ∀ s, 0 ≤ v s})
    (hG : ∀ (v : S → ℝ) (t : ℝ), (∀ s, 0 ≤ v s) → 0 < t → G (t • v) = t * G v)
    (hGpos : ∀ v : S → ℝ, (∀ s, 0 < v s) → 0 < G v)
    (ha : ∀ s, 0 < a s) (hR : ∀ s j, 0 ≤ R s j) {j0 : J} (hj0 : ∀ s, 0 < R s j0) :
    ∃ (m : ℝ) (zs : J → ℝ), 0 < m ∧
      (∀ (c : ℝ) (z : J → ℝ), 0 < c → (∀ j, 0 ≤ z j) → c + ∑ j, q j * z j ≤ y → 0 < Mt G a R z →
        U ρ c + β * A * U ρ (Mt G a R z) ≤ nextA ρ β m A * U ρ y) ∧
      U ρ (c0 ρ β m A y) + β * A * U ρ (Mt G a R ((y - c0 ρ β m A y) • zs)) =
        nextA ρ β m A * U ρ y := by
  obtain ⟨zs, hzs, hq1, hm, hb⟩ := best_weighted hq hGc hG hGpos ha hR hj0
  refine ⟨Mt G a R zs, zs, hm, fun c z hc hz hbud hMz =>
    hist_step hρ1 hρ0 hβ hA hm hy hb hc hz hbud hMz, ?_⟩
  exact (hist_attained hρ1 hβ hA hm hy hG (fun s => (ha s).le) hR hzs hq1 rfl).2

end EZBest

end

#print axioms EZBest.best_exists
#print axioms EZBest.hist_value
