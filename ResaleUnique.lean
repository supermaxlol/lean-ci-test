import ResaleDemand

/-! Stage 731 (draft): a UNIQUE clearing resale price (727's open item: uniqueness).

Quasilinear households: household `k` values a trade share `x ∈ [0, 1]` at `u k x − p · b k · x` (`b k > 0` a buyer
paying `p` per unit, `b k < 0` a seller receiving it), `u k` continuous with the whole value strictly concave in `x`.
(i)   `share_anti`: whatever the sign of `b k`, the optimal trade `b k · g k p` weakly FALLS as the price rises
      (a two-line revealed-preference argument; no differentiability).
(ii)  `excess_anti`: with outside supply `sup` strictly increasing, excess demand `E p = Σ b k g k p − sup p` is
      strictly decreasing.
(iii) `resale_unique`: so, with the boundary signs `E 0 ≥ 0 ≥ E q`, exactly one clearing resale price lies in
      `[0, q]` (727 existence + 717 `clearing_unique`).
Not claimed: the boundary signs (still assumed); strictness without a strictly increasing outside supply (with only
household sellers, `E` is weakly decreasing and the clearing set is an interval).
Status: PROVED ON PAPER, Lean draft not yet compiled. 
Update 2026-12-02: partly closed by later stages: boundary signs derived (734). The rest stays OPEN.
-/
noncomputable section
open scoped BigOperators
open Set

namespace ResaleUnique

/-- (i) Quasilinear optimal trades fall with the price. -/
lemma share_anti {u : ℝ → ℝ} {b : ℝ} {g : ℝ → ℝ} (hg : ∀ p, g p ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ p, ∀ x ∈ Icc (0 : ℝ) 1, u x - p * b * x ≤ u (g p) - p * b * g p) {p p' : ℝ}
    (h : p ≤ p') : b * g p' ≤ b * g p := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  have a := hmax p (g p') (hg p')
  have c := hmax p' (g p) (hg p)
  by_contra hc
  push Not at hc
  have : 0 < (p' - p) * (b * g p' - b * g p) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- (ii) Strictly falling excess demand. -/
theorem excess_anti {ι : Type*} [Fintype ι] {u : ι → ℝ → ℝ} {b : ι → ℝ} {g : ι → ℝ → ℝ}
    (hg : ∀ k p, g k p ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ k p, ∀ x ∈ Icc (0 : ℝ) 1, u k x - p * b k * x ≤ u k (g k p) - p * b k * g k p)
    {sup : ℝ → ℝ} (hs : StrictMono sup) : StrictAnti fun p => ∑ k, b k * g k p - sup p := by
  intro p p' h
  have h1 : ∑ k, b k * g k p' ≤ ∑ k, b k * g k p :=
    Finset.sum_le_sum fun k _ => share_anti (hg k) (hmax k) h.le
  have h2 := hs h
  show ∑ k, b k * g k p' - sup p' < ∑ k, b k * g k p - sup p
  linarith

/-- (iii) Existence and uniqueness of the clearing resale price. -/
theorem resale_unique {ι : Type*} [Fintype ι] {u : ι → ℝ → ℝ} (hu : ∀ k, Continuous (u k)) (b : ι → ℝ)
    (hsc : ∀ k p, StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x => u k x - p * b k * x))
    {sup : ℝ → ℝ} (hs : Continuous sup) (hsm : StrictMono sup) {q : ℝ} (hq : 0 ≤ q) :
    ∃ g : ι → ℝ → ℝ, (∀ k, Continuous (g k)) ∧
      (0 ≤ ∑ k, b k * g k 0 - sup 0 → ∑ k, b k * g k q - sup q ≤ 0 →
        ∃ p ∈ Icc 0 q, ∑ k, b k * g k p - sup p = 0 ∧
          ∀ p' ∈ Icc 0 q, ∑ k, b k * g k p' - sup p' = 0 → p' = p) := by
  obtain ⟨g, hgc, hg, hex⟩ := ResaleDemand.resale_clears
    (V := fun k pz => u k pz.2 - pz.1 * b k * pz.2)
    (fun k => ((hu k).comp continuous_snd).sub ((continuous_fst.mul continuous_const).mul continuous_snd))
    hsc b hs hq
  refine ⟨g, hgc, fun h0 hq' => ?_⟩
  obtain ⟨p, hp, hE⟩ := hex h0 hq'
  have hanti := excess_anti (u := u) (b := b) (fun k p => (hg k p).1) (fun k p => (hg k p).2) hsm
  exact ⟨p, hp, hE, fun p' hp' hE' =>
    ResalePrice.clearing_unique (hanti.strictAntiOn _) hp' hp hE' hE⟩

end ResaleUnique

end

#print axioms ResaleUnique.resale_unique
