import Mathlib
import DebreuAssembly
import StrictRationalisation

/-!
# Stage 392 (draft): strict potentials for Debreu's consumers (problem 2, limit (i))

`StrictRationalisation.strict_rationalisation` turns continuous Afriat potentials `U, λ` with
**strict slack** (`U p < U p' + λ p' · p' · (x p − x p')` whenever `x p ≠ x p'`) into a strictly
concave, strictly monotone utility with each observed bundle the **unique** maximiser on its
budget. This file builds such potentials for Debreu's consumers of `DebreuAssembly`:

* `F_strictAnti`: the potential `F K a = G K (arccos a)` is strictly decreasing on `[0, 1]`.
* `perturb_strict`: a Lipschitz perturbation with `κ ≤ ν/2 · (1 − δ₀)` keeps half the margin.
* `strict_weight`: Debreu's weight `A p_k + Z_k` has Afriat inequalities on the cap that are
  strict for `p ≠ q`. Where the price change `q_k − p_k (q · p)` is nonzero, strictness comes
  from the leftover margin; where it is zero, `q_k < p_k` and `F` is strictly decreasing.
* `strict_debreu_consumer`, `strict_debreu_assembly`: a Walras excess demand `z` that is
  bounded and Lipschitz on the cap is, at every price of the cap, the sum of `n` trades, each
  the **unique** maximiser of a continuous, strictly concave, strictly monotone utility.

Limits (honest scope): `z` must be bounded and Lipschitz (Euclidean distance) on the cap, the
regime of `DebreuAssembly`; Debreu (1974) needs only continuity, and the merely continuous case
stays open. The smallness condition on `A` is the one of `DebreuAssembly` with `ν` halved, and
`ν > 0` is required. Constants are not sharp.
-/

noncomputable section

open Real Set MarginLemma DebreuAssembly

namespace StrictPotentials

/-! ### `F` is strictly decreasing -/

theorem g_pos (K t : ℝ) (h0 : 0 < t) (h1 : t < π / 2) : 0 < g K t := by
  unfold g
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  positivity

theorem G_continuous (K : ℝ) : Continuous (G K) :=
  continuous_iff_continuousAt.2 fun x => (G_hasDerivAt K x).continuousAt

theorem G_strictMonoOn (K : ℝ) : StrictMonoOn (G K) (Icc 0 (π / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (π / 2))
  · exact (G_continuous K).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    rw [(G_hasDerivAt K x).deriv]
    exact g_pos K x hx.1 hx.2

/-- **`F` is strictly decreasing on `[0, 1]`.** -/
theorem F_strictAnti (K a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : F K b < F K a := by
  unfold F
  exact G_strictMonoOn K ⟨arccos_nonneg b, arccos_le_pi_div_two.mpr (by linarith)⟩
    ⟨arccos_nonneg a, arccos_le_pi_div_two.mpr ha⟩ (arccos_lt_arccos (by linarith) hab hb)

theorem F_continuous (K : ℝ) : Continuous (F K) :=
  (G_continuous K).comp continuous_arccos

theorem L_continuous (K : ℝ) : Continuous (L K) := by
  show Continuous fun a => sin (arccos a) * cos (arccos a) * exp (-K * arccos a)
  exact ((continuous_sin.comp continuous_arccos).mul (continuous_cos.comp continuous_arccos)).mul
    (continuous_exp.comp (continuous_const.mul continuous_arccos))

/-! ### Perturbation keeping half the margin -/

/-- **A Lipschitz perturbation keeps half the margin.** -/
theorem perturb_strict (V lam0 w0 c d δp δq ν κ δ0 : ℝ) (hδ0 : δ0 < 1) (hν : 0 ≤ ν)
    (hp : |δp| ≤ δ0) (hq : |δq| ≤ δ0) (hl : 0 ≤ lam0) (hw : 0 ≤ w0) (hd : 0 ≤ d)
    (hm : V + ν * d * (lam0 * w0 * |c|) ≤ lam0 * w0 * c)
    (hlip : |δp - δq| ≤ κ * d) (hκ : κ ≤ ν / 2 * (1 - δ0)) :
    V + ν / 2 * d * (lam0 * w0 * |c|) ≤ lam0 / (1 + δq) * (w0 * (1 + δp)) * c := by
  have _hp := hp
  have hB : 0 ≤ lam0 * w0 * |c| := mul_nonneg (mul_nonneg hl hw) (abs_nonneg _)
  have hq1' : 1 - δ0 ≤ 1 + δq := by have := neg_abs_le δq; linarith
  have hq1 : 0 < 1 + δq := by linarith
  have habs : |(δp - δq) * (lam0 * w0 * c)| = |δp - δq| * (lam0 * w0 * |c|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg hw]
  have h1 : |δp - δq| * (lam0 * w0 * |c|) ≤ κ * d * (lam0 * w0 * |c|) :=
    mul_le_mul_of_nonneg_right hlip hB
  have h2 : κ * d * (lam0 * w0 * |c|) ≤ ν / 2 * (1 - δ0) * d * (lam0 * w0 * |c|) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ hd) hB
  have h3 : ν / 2 * (1 - δ0) * d * (lam0 * w0 * |c|) ≤
      ν / 2 * d * (lam0 * w0 * |c|) * (1 + δq) := by
    have h4 : 0 ≤ ν / 2 * d * (lam0 * w0 * |c|) :=
      mul_nonneg (mul_nonneg (by linarith) hd) hB
    have h5 := mul_le_mul_of_nonneg_left hq1' h4
    linarith
  have h6 := neg_abs_le ((δp - δq) * (lam0 * w0 * c))
  rw [habs] at h6
  have h7 : -(ν / 2 * d * (lam0 * w0 * |c|)) ≤ (δp - δq) * (lam0 * w0 * c) / (1 + δq) := by
    rw [le_div_iff₀ hq1]
    linarith
  have e : lam0 / (1 + δq) * (w0 * (1 + δp)) * c =
      lam0 * w0 * c + (δp - δq) * (lam0 * w0 * c) / (1 + δq) := by
    field_simp
    ring
  rw [e]
  linarith

/-! ### Strict Afriat inequalities for Debreu's weight -/

section NDim

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Debreu consumer `k`'s multiplier at `q`. -/
def lamD (K A : ℝ) (Zk : (S → ℝ) → ℝ) (k : S) (q : S → ℝ) : ℝ :=
  L K (q k) / (A * (1 + Zk q / (A * q k)))

omit [DecidableEq S] in
theorem dist2_pos {p q : S → ℝ} (h : p ≠ q) : 0 < dist2 p q := by
  obtain ⟨s, hs⟩ := Function.ne_iff.mp h
  unfold dist2
  apply Real.sqrt_pos.mpr
  have h0 : p s - q s ≠ 0 := sub_ne_zero.mpr hs
  have h1 : 0 < (p s - q s) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h0))
  exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun s => (p s - q s) ^ 2)
    (fun s _ => sq_nonneg _) (Finset.mem_univ s))

/-- **Strict Afriat inequalities for Debreu's weight `A p_k + Z_k`.** With the smallness
condition of `DebreuAssembly` at `ν / 2` and `ν > 0`, the Afriat inequalities hold on the cap and
are strict whenever `p ≠ q`. -/
theorem strict_weight (P : Set (S → ℝ)) (K σ μ ε β ν : ℝ) (hK0 : 0 ≤ K) (hσ : 0 < σ)
    (hK : 14 ≤ K * σ) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 40) (hε0 : 0 < ε) (hεβ : ε ≤ β) (hβ : β ≤ 1)
    (hσa : ∀ a, ε ≤ a → a ≤ β → σ ^ 2 ≤ 4 * a ^ 2 * (1 - a ^ 2))
    (hν : 0 < ν) (hν1 : ν ≤ μ * σ / 2) (hν2 : 3 * ν ≤ ε) (k : S)
    (hP : ∀ q ∈ P, ∑ s, q s ^ 2 = 1 ∧ (∀ s, 0 ≤ q s) ∧ ε ≤ q k ∧ q k ≤ β)
    (Zk : (S → ℝ) → ℝ) (A M Lz δ0 : ℝ) (hA : 0 < A) (hLz : 0 ≤ Lz)
    (hZ : ∀ q ∈ P, |Zk q| ≤ M) (hZl : ∀ p ∈ P, ∀ q ∈ P, |Zk p - Zk q| ≤ Lz * dist2 p q)
    (hδ0 : δ0 < 1) (hMA : M / (A * ε) ≤ δ0)
    (hLA : Lz / (A * ε) + M / (A * ε ^ 2) ≤ ν / 2 * (1 - δ0)) :
    ∀ p ∈ P, ∀ q ∈ P,
      F K (p k) - F K (q k) ≤ lamD K A Zk k q * (A * p k + Zk p) * (q k - p k * dot q p) ∧
      (p ≠ q → F K (p k) - F K (q k) <
        lamD K A Zk k q * (A * p k + Zk p) * (q k - p k * dot q p)) := by
  obtain ⟨h1, h2⟩ := debreu_delta P (fun q => q k) Zk dist2 A ε M Lz hA hε0
    (fun q hq => (hP q hq).2.2.1) hZ hZl (fun p _ q _ => coord_le_dist2 k p q) hLz
  intro p hp q hq
  obtain ⟨hpu, hp0, hpk1, hpk2⟩ := hP p hp
  obtain ⟨hqu, hq0, hqk1, hqk2⟩ := hP q hq
  have hpk : 0 < p k := hε0.trans_le hpk1
  have hqk : 0 < q k := hε0.trans_le hqk1
  have hdp : |Zk p / (A * p k)| ≤ δ0 := (h1 p hp).trans hMA
  have hdq : |Zk q / (A * q k)| ≤ δ0 := (h1 q hq).trans hMA
  have hm := margin_nd K σ μ ε β ν hσ hK hμ0 hμ hε0.le hεβ hβ hσa hν.le hν1 hν2 k p q hpu hqu
    hp0 hq0 hqk1 hqk2 hpk1 hpk2
  have hd0 : 0 ≤ dist2 p q := Real.sqrt_nonneg _
  have hL := (L_bounds K σ ε β hK0 hσ hε0.le hεβ hβ hσa (q k) hqk1 hqk2).1
  have hLpos : 0 < L K (q k) := lt_of_lt_of_le (by positivity) hL
  have key := perturb_strict (F K (p k) - F K (q k)) (L K (q k)) (p k)
    (q k - p k * dot q p) (dist2 p q) (Zk p / (A * p k)) (Zk q / (A * q k)) ν
    (Lz / (A * ε) + M / (A * ε ^ 2)) δ0 hδ0 hν.le hdp hdq hLpos.le hpk.le hd0 hm
    (h2 p hp q hq) hLA
  have hδq : 0 < 1 + Zk q / (A * q k) := by
    have := neg_abs_le (Zk q / (A * q k))
    linarith
  have hApk : A * p k ≠ 0 := (mul_pos hA hpk).ne'
  have e1 : A * p k + Zk p = A * (p k * (1 + Zk p / (A * p k))) := by
    field_simp
  have e : L K (q k) / (A * (1 + Zk q / (A * q k))) * (A * p k + Zk p) =
      L K (q k) / (1 + Zk q / (A * q k)) * (p k * (1 + Zk p / (A * p k))) := by
    have hqk' : A * q k ≠ 0 := (mul_pos hA hqk).ne'
    have hδq' : 1 + Zk q / (A * q k) ≠ 0 := hδq.ne'
    rw [e1]
    field_simp
  unfold lamD
  rw [e]
  have hB0 : 0 ≤ ν / 2 * dist2 p q * (L K (q k) * p k * |q k - p k * dot q p|) :=
    mul_nonneg (mul_nonneg (by linarith) hd0)
      (mul_nonneg (mul_nonneg hLpos.le hpk.le) (abs_nonneg _))
  refine ⟨by linarith, fun hne => ?_⟩
  have hdpos : 0 < dist2 p q := dist2_pos hne
  by_cases hc : q k - p k * dot q p = 0
  · rw [hc, mul_zero]
    have hd2 := dist2_sq p q hpu hqu
    have ht : dot q p < 1 := by
      have := pow_pos hdpos 2
      linarith
    have h5 := mul_lt_mul_of_pos_left ht hpk
    have hlt : q k < p k := by linarith
    have := F_strictAnti K (q k) (p k) hqk.le hlt (hpk2.trans hβ)
    linarith
  · have hB : 0 < ν / 2 * dist2 p q * (L K (q k) * p k * |q k - p k * dot q p|) :=
      mul_pos (mul_pos (by linarith) hdpos) (mul_pos (mul_pos hLpos hpk) (abs_pos.mpr hc))
    linarith

end NDim

/-! ### The cap as a compact space, and the assembly -/

section Cap

variable {n : ℕ}

/-- The cap: unit prices with every coordinate in `[ε, β]`. -/
def capSet (n : ℕ) (ε β : ℝ) : Set (Fin n → ℝ) :=
  {q | ∑ s, q s ^ 2 = 1 ∧ ∀ s, ε ≤ q s ∧ q s ≤ β}

theorem cap_compact (ε β : ℝ) : IsCompact (capSet n ε β) := by
  have h1 : IsClosed {q : Fin n → ℝ | ∑ s, q s ^ 2 = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have h2 : IsClosed {q : Fin n → ℝ | ∀ s, ε ≤ q s ∧ q s ≤ β} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun s =>
      (isClosed_le continuous_const (continuous_apply s)).inter
        (isClosed_le (continuous_apply s) continuous_const)
  have hc : IsClosed (capSet n ε β) := h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hc
    fun q hq s _ => hq.2 s

theorem cont_of_strictConcave {u : (Fin n → ℝ) → ℝ} (h : StrictConcaveOn ℝ univ u) :
    Continuous u := by
  have := h.concaveOn.continuousOn_interior
  rw [interior_univ] at this
  exact continuousOn_univ.mp this

/-- **Each Debreu consumer has a unique optimum.** On the cap, with `Z_k` bounded and
Lipschitz and `A` large (the `DebreuAssembly` condition with `ν` halved, `ν > 0`), the trade
`x_k(p)` is the unique maximiser of a continuous, strictly concave, strictly monotone utility
on the budget `p · y ≤ 0`. -/
theorem strict_debreu_consumer (K σ μ ε β ν : ℝ) (hK0 : 0 ≤ K) (hσ : 0 < σ)
    (hK : 14 ≤ K * σ) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 40) (hε0 : 0 < ε) (hεβ : ε ≤ β) (hβ : β ≤ 1)
    (hσa : ∀ a, ε ≤ a → a ≤ β → σ ^ 2 ≤ 4 * a ^ 2 * (1 - a ^ 2))
    (hν : 0 < ν) (hν1 : ν ≤ μ * σ / 2) (hν2 : 3 * ν ≤ ε) (k : Fin n)
    (hne : (capSet n ε β).Nonempty)
    (Zk : (Fin n → ℝ) → ℝ) (A M Lz δ0 : ℝ) (hA : 0 < A) (hLz : 0 ≤ Lz)
    (hZ : ∀ q ∈ capSet n ε β, |Zk q| ≤ M)
    (hZl : ∀ p ∈ capSet n ε β, ∀ q ∈ capSet n ε β, |Zk p - Zk q| ≤ Lz * dist2 p q)
    (hδ0 : δ0 < 1) (hMA : M / (A * ε) ≤ δ0)
    (hLA : Lz / (A * ε) + M / (A * ε ^ 2) ≤ ν / 2 * (1 - δ0)) :
    ∃ u : (Fin n → ℝ) → ℝ, Continuous u ∧ StrictConcaveOn ℝ univ u ∧ StrictMono u ∧
      ∀ p ∈ capSet n ε β, WeightPkReduction.dot p (trade A Zk k p) = 0 ∧
        ∀ y, WeightPkReduction.dot p y ≤ 0 → y ≠ trade A Zk k p →
          u y < u (trade A Zk k p) := by
  have hC : ∀ q ∈ capSet n ε β, ∑ s, q s ^ 2 = 1 ∧ ∀ s, ε ≤ q s ∧ q s ≤ β := fun q hq => hq
  have hP' : ∀ q ∈ capSet n ε β, ∑ s, q s ^ 2 = 1 ∧ (∀ s, 0 ≤ q s) ∧ ε ≤ q k ∧ q k ≤ β :=
    fun q hq => ⟨(hC q hq).1, fun s => hε0.le.trans ((hC q hq).2 s).1, ((hC q hq).2 k).1,
      ((hC q hq).2 k).2⟩
  have : CompactSpace ↥(capSet n ε β) := isCompact_iff_compactSpace.mp (cap_compact ε β)
  have : Nonempty ↥(capSet n ε β) := hne.to_subtype
  have hW := strict_weight (capSet n ε β) K σ μ ε β ν hK0 hσ hK hμ0 hμ hε0 hεβ hβ hσa hν hν1
    hν2 k hP' Zk A M Lz δ0 hA hLz hZ hZl hδ0 hMA hLA
  obtain ⟨h1, -⟩ := debreu_delta (capSet n ε β) (fun q => q k) Zk dist2 A ε M Lz hA hε0
    (fun q hq => (hP' q hq).2.2.1) hZ hZl (fun p _ q _ => coord_le_dist2 k p q) hLz
  -- continuity of the data on the cap
  have hpkc : Continuous fun p : ↥(capSet n ε β) => p.1 k :=
    (continuous_apply k).comp continuous_subtype_val
  have hpsc : ∀ s, Continuous fun p : ↥(capSet n ε β) => p.1 s :=
    fun s => (continuous_apply s).comp continuous_subtype_val
  have hZc : Continuous fun p : ↥(capSet n ε β) => Zk p.1 := by
    rw [continuous_iff_continuousAt]
    intro p0
    have hd : Continuous fun p : ↥(capSet n ε β) => dist2 p.1 p0.1 := by
      show Continuous fun p : ↥(capSet n ε β) => √(∑ s, (p.1 s - p0.1 s) ^ 2)
      exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun s _ =>
        ((hpsc s).sub continuous_const).pow 2)
    have hd0 : dist2 p0.1 p0.1 = 0 := by simp [dist2]
    have ht : Filter.Tendsto (fun p : ↥(capSet n ε β) => Lz * dist2 p.1 p0.1) (nhds p0)
        (nhds 0) := by
      have hc : Continuous fun p : ↥(capSet n ε β) => Lz * dist2 p.1 p0.1 :=
        continuous_const.mul hd
      have := hc.tendsto p0
      simpa [hd0] using this
    show Filter.Tendsto (fun p : ↥(capSet n ε β) => Zk p.1) (nhds p0) (nhds (Zk p0.1))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) ht
    exact (Real.norm_eq_abs _).trans_le (hZl p.1 p.2 p0.1 p0.2)
  have hden : ∀ p : ↥(capSet n ε β), 0 < A * (1 + Zk p.1 / (A * p.1 k)) := by
    intro p
    have hδ : |Zk p.1 / (A * p.1 k)| ≤ δ0 := (h1 p.1 p.2).trans hMA
    have := neg_abs_le (Zk p.1 / (A * p.1 k))
    exact mul_pos hA (by linarith)
  have hlam : ∀ p : ↥(capSet n ε β), 0 < lamD K A Zk k p.1 := by
    intro p
    have hL := (L_bounds K σ ε β hK0 hσ hε0.le hεβ hβ hσa (p.1 k) (hP' p.1 p.2).2.2.1
      (hP' p.1 p.2).2.2.2).1
    exact div_pos (lt_of_lt_of_le (by positivity) hL) (hden p)
  have hUc : Continuous fun p : ↥(capSet n ε β) => F K (p.1 k) := (F_continuous K).comp hpkc
  have hlc : Continuous fun p : ↥(capSet n ε β) => lamD K A Zk k p.1 := by
    show Continuous fun p : ↥(capSet n ε β) => L K (p.1 k) / (A * (1 + Zk p.1 / (A * p.1 k)))
    refine ((L_continuous K).comp hpkc).div
      (continuous_const.mul (continuous_const.add (hZc.div (continuous_const.mul hpkc)
        fun p => ?_))) fun p => (hden p).ne'
    exact (mul_pos hA (hε0.trans_le (hP' p.1 p.2).2.2.1)).ne'
  have hxc : Continuous fun p : ↥(capSet n ε β) => trade A Zk k p.1 := by
    apply continuous_pi
    intro s
    show Continuous fun p : ↥(capSet n ε β) =>
      (A * p.1 k + Zk p.1) * ((if s = k then 1 else 0) - p.1 k * p.1 s)
    exact ((continuous_const.mul hpkc).add hZc).mul (continuous_const.sub (hpkc.mul (hpsc s)))
  have hsum : ∀ p p' : ↥(capSet n ε β),
      ∑ i, p'.1 i * (trade A Zk k p.1 i - trade A Zk k p'.1 i) =
        (A * p.1 k + Zk p.1) * (p'.1 k - p.1 k * dot p'.1 p.1) := by
    intro p p'
    calc ∑ i, p'.1 i * (trade A Zk k p.1 i - trade A Zk k p'.1 i)
        = WeightPkReduction.dot p'.1 (trade A Zk k p.1) -
            WeightPkReduction.dot p'.1 (trade A Zk k p'.1) := by
          unfold WeightPkReduction.dot
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = (A * p.1 k + Zk p.1) * (p'.1 k - p.1 k * dot p'.1 p.1) := by
          rw [trade_value, trade_budget A Zk k p'.1 (hC p'.1 p'.2).1, sub_zero, dot_eq]
  have hs0 : ∀ p p' : ↥(capSet n ε β), F K (p.1 k) ≤ F K (p'.1 k) +
      lamD K A Zk k p'.1 * ∑ i, p'.1 i * (trade A Zk k p.1 i - trade A Zk k p'.1 i) := by
    intro p p'
    have := (hW p.1 p.2 p'.1 p'.2).1
    rw [hsum p p']
    linarith
  have hs : ∀ p p' : ↥(capSet n ε β), trade A Zk k p.1 ≠ trade A Zk k p'.1 →
      F K (p.1 k) < F K (p'.1 k) +
        lamD K A Zk k p'.1 * ∑ i, p'.1 i * (trade A Zk k p.1 i - trade A Zk k p'.1 i) := by
    intro p p' hne'
    have hpp : p.1 ≠ p'.1 := fun h => hne' (by rw [h])
    have := (hW p.1 p.2 p'.1 p'.2).2 hpp
    rw [hsum p p']
    linarith
  have hpr0 : ∀ (p : ↥(capSet n ε β)) (i : Fin n), 0 < p.1 i :=
    fun p i => hε0.trans_le ((hC p.1 p.2).2 i).1
  obtain ⟨φ, hsc, hsm, -, hmax⟩ := StrictRationalisation.strict_rationalisation
    (P := ↥(capSet n ε β)) (U := fun p => F K (p.1 k)) (lam := fun p => lamD K A Zk k p.1)
    (pr := fun p => p.1) (x := fun p => trade A Zk k p.1)
    hUc hlc continuous_subtype_val hxc hlam hpr0 hs0 hs
  refine ⟨_, cont_of_strictConcave hsc, hsc, hsm, fun p hp =>
    ⟨trade_budget A Zk k p (hC p hp).1, fun y hy hne' => ?_⟩⟩
  have e : ∑ i, p i * (y i - trade A Zk k p i) =
      WeightPkReduction.dot p y - WeightPkReduction.dot p (trade A Zk k p) := by
    unfold WeightPkReduction.dot
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine hmax ⟨p, hp⟩ y ?_ hne'
  show ∑ i, p i * (y i - trade A Zk k p i) ≤ 0
  rw [e, trade_budget A Zk k p (hC p hp).1]
  linarith

/-- **Strict assembly.** A Walras excess demand `z` that is bounded by `M` and `Lz`-Lipschitz
on the cap is, at every price of the cap, the sum of `n` consumers' trades, each the **unique**
maximiser of a continuous, strictly concave, strictly monotone utility on its budget. -/
theorem strict_debreu_assembly (K σ μ ε β ν : ℝ) (hK0 : 0 ≤ K) (hσ : 0 < σ)
    (hK : 14 ≤ K * σ) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 40) (hε0 : 0 < ε) (hεβ : ε ≤ β) (hβ : β ≤ 1)
    (hσa : ∀ a, ε ≤ a → a ≤ β → σ ^ 2 ≤ 4 * a ^ 2 * (1 - a ^ 2))
    (hν : 0 < ν) (hν1 : ν ≤ μ * σ / 2) (hν2 : 3 * ν ≤ ε)
    (hne : (capSet n ε β).Nonempty)
    (z : (Fin n → ℝ) → Fin n → ℝ) (A M Lz δ0 : ℝ) (hA : 0 < A) (hLz : 0 ≤ Lz)
    (hZ : ∀ k, ∀ q ∈ capSet n ε β, |z q k| ≤ M)
    (hZl : ∀ k, ∀ p ∈ capSet n ε β, ∀ q ∈ capSet n ε β, |z p k - z q k| ≤ Lz * dist2 p q)
    (hW : ∀ p ∈ capSet n ε β, WeightPkReduction.dot p (z p) = 0)
    (hδ0 : δ0 < 1) (hMA : M / (A * ε) ≤ δ0)
    (hLA : Lz / (A * ε) + M / (A * ε ^ 2) ≤ ν / 2 * (1 - δ0)) :
    ∃ u : Fin n → (Fin n → ℝ) → ℝ,
      (∀ k, Continuous (u k) ∧ StrictConcaveOn ℝ univ (u k) ∧ StrictMono (u k)) ∧
      ∀ p ∈ capSet n ε β,
        (∀ k, WeightPkReduction.dot p (trade A (fun q => z q k) k p) = 0 ∧
          ∀ y, WeightPkReduction.dot p y ≤ 0 → y ≠ trade A (fun q => z q k) k p →
            u k y < u k (trade A (fun q => z q k) k p)) ∧
        ∀ s, z p s = ∑ k, trade A (fun q => z q k) k p s := by
  have h := fun k => strict_debreu_consumer K σ μ ε β ν hK0 hσ hK hμ0 hμ hε0 hεβ hβ hσa hν hν1
    hν2 k hne (fun q => z q k) A M Lz δ0 hA hLz (hZ k) (hZl k) hδ0 hMA hLA
  choose u hu1 hu2 hu3 hu4 using h
  refine ⟨u, fun k => ⟨hu1 k, hu2 k, hu3 k⟩, fun p hp => ⟨fun k => hu4 k p hp, fun s => ?_⟩⟩
  have := debreu_decomp A p (z p) hp.1 (hW p hp) s
  simpa only [trade] using this

end Cap

end StrictPotentials

end

#print axioms StrictPotentials.F_strictAnti
#print axioms StrictPotentials.perturb_strict
#print axioms StrictPotentials.strict_weight
#print axioms StrictPotentials.cap_compact
#print axioms StrictPotentials.cont_of_strictConcave
#print axioms StrictPotentials.strict_debreu_consumer
#print axioms StrictPotentials.strict_debreu_assembly
