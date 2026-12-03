import ResaleUnique

/-! Stage 734 (draft): the boundary signs of resale excess demand, derived (717/727/731's open item).

Setting of 731 (quasilinear households, trade value `u k x − p · b k · x` strictly concave in `x ∈ [0, 1]`,
`b k > 0` buyers, `b k < 0` sellers; outside supply `sup` continuous and strictly increasing).
(i)   `zero_of_antitone`: a seller whose non-price value `u k` does not rise as it sells (it gets nothing from
      parting with its unit except the price) sells NOTHING at price 0.
(ii)  `excess_zero`: hence, if outside supply is zero at price zero (`sup 0 ≤ 0`), excess demand at price 0 is
      `E(0) ≥ 0`. This sign is now derived, not assumed.
(iii) `resale_regimes`: the sign at the new-unit price `q` is not an assumption but the regime split of 717:
      either `E(q) ≤ 0` and there is exactly one clearing resale price in `[0, q]` (731), or `E(q) > 0`, i.e.
      buyers still want installed units at the new-unit price, so new units are produced and 717(a) applies
      (resale price = `q`). Every case is covered.
Not claimed: that the no-production regime occurs for given primitives (it is one of the two cases).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open Set

namespace ResaleBoundary

/-- (i) A seller with a non-rising value of selling sells nothing at a zero price. -/
lemma zero_of_antitone {u : ℝ → ℝ} (hsc : StrictConcaveOn ℝ (Icc (0 : ℝ) 1) u)
    (ha : AntitoneOn u (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hmax : u 0 ≤ u x) : x = 0 := by
  by_contra hne
  have hx0 : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hne)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hm : x / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
  have key := hsc.2 h0 hx (ne_of_lt hx0) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add] at key
  have e : 1 / 2 * x = x / 2 := by ring
  rw [e] at key
  have hle : u (x / 2) ≤ u 0 := ha h0 hm (by linarith)
  linarith

/-- (ii)+(iii) Both regimes, with the sign at zero derived. -/
theorem resale_regimes {ι : Type*} [Fintype ι] {u : ι → ℝ → ℝ} (hu : ∀ k, Continuous (u k)) (b : ι → ℝ)
    (hsc : ∀ k p, StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x => u k x - p * b k * x))
    (hsell : ∀ k, b k < 0 → AntitoneOn (u k) (Icc (0 : ℝ) 1))
    {sup : ℝ → ℝ} (hs : Continuous sup) (hsm : StrictMono sup) (hs0 : sup 0 ≤ 0) {q : ℝ} (hq : 0 ≤ q) :
    ∃ g : ι → ℝ → ℝ, (∀ k, Continuous (g k)) ∧ 0 ≤ ∑ k, b k * g k 0 - sup 0 ∧
      ((∃ p ∈ Icc 0 q, ∑ k, b k * g k p - sup p = 0 ∧
          ∀ p' ∈ Icc 0 q, ∑ k, b k * g k p' - sup p' = 0 → p' = p) ∨
        0 < ∑ k, b k * g k q - sup q) := by
  obtain ⟨g, hgc, hg, hex⟩ := ResaleDemand.resale_clears
    (V := fun k pz => u k pz.2 - pz.1 * b k * pz.2)
    (fun k => ((hu k).comp continuous_snd).sub ((continuous_fst.mul continuous_const).mul continuous_snd))
    hsc b hs hq
  have hterm : ∀ k, 0 ≤ b k * g k 0 := by
    intro k
    rcases lt_or_ge (b k) 0 with hb | hb
    · have hsc0 : StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (u k) := by simpa using hsc k 0
      have hmax : u k 0 ≤ u k (g k 0) := by
        have := (hg k 0).2 0 ⟨le_rfl, zero_le_one⟩
        simpa using this
      rw [zero_of_antitone hsc0 (hsell k hb) (hg k 0).1 hmax, mul_zero]
    · exact mul_nonneg hb (hg k 0).1.1
  have hE0 : 0 ≤ ∑ k, b k * g k 0 - sup 0 := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hterm k
    linarith
  refine ⟨g, hgc, hE0, ?_⟩
  by_cases hq' : ∑ k, b k * g k q - sup q ≤ 0
  · left
    obtain ⟨p, hp, hE⟩ := hex hE0 hq'
    have hanti := ResaleUnique.excess_anti (u := u) (b := b) (fun k p => (hg k p).1)
      (fun k p => (hg k p).2) hsm
    exact ⟨p, hp, hE, fun p' hp' hE' =>
      ResalePrice.clearing_unique (hanti.strictAntiOn _) hp' hp hE' hE⟩
  · right; push_neg at hq'; exact hq'

end ResaleBoundary

end

#print axioms ResaleBoundary.resale_regimes
