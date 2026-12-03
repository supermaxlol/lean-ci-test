import Lemons

/-! Stage 764 (draft): ACTIVE lemons resale (`g (1 − f) > 1`), the open item of Stage 760.

Units `k ∈ U` have qualities `v k > 0` known to their holders and weights `w k > 0`. At price `p` the
units offered are `Sel p = {k ∈ U : v k < (1 − f) p}`; buyers pay `g` times the average quality offered.
A pooling equilibrium with trade is a price `p > 0` with `Sel p` nonempty and
`p · Σ_{Sel p} w = g · Σ_{Sel p} w v`.

(i)   `sel_mono`, `cross`, `price_mono`: offered sets are nested in the price, and the pooling price of
      an offered set rises when the set grows (added units are better than every unit already offered).
(ii)  `exists_largest`: if `g (1 − f) > 1`, a pooling equilibrium with trade EXISTS for every finite set
      of units with positive qualities, and there is a LARGEST one: it sells every unit sold in any
      equilibrium, at the highest equilibrium price. The proof takes, among offered sets `B` with
      `B ⊆ Sel(price B)`, one of largest size; it is a fixed point.
(iii) `resale_path`: at every date of a loop with `g_t (1 − f_t) > 1` the resale market has its largest
      equilibrium, and the path of these prices is unique.

Together with Stage 760 (`g (1 − f) ≤ 1` gives no trade) this settles existence of a pooling resale
price for every value of `g (1 − f)`. Not claimed: smaller equilibria are not ruled out (there can be
several); feeding resale proceeds back into household financing; separating mechanisms. -/
noncomputable section
open scoped BigOperators
open Finset Classical

namespace LemonsActive

variable {ι : Type*}

/-- Units offered at price `p`. -/
def Sel (U : Finset ι) (v : ι → ℝ) (f p : ℝ) : Finset ι := U.filter fun k => v k < (1 - f) * p

/-- Pooling price of an offered set: `g` times its average quality. -/
def price (g : ℝ) (w v : ι → ℝ) (B : Finset ι) : ℝ := g * (∑ k ∈ B, w k * v k) / ∑ k ∈ B, w k

/-- A pooling equilibrium with trade. -/
def IsEq (U : Finset ι) (w v : ι → ℝ) (f g p : ℝ) : Prop :=
  0 < p ∧ (Sel U v f p).Nonempty ∧
    p * ∑ k ∈ Sel U v f p, w k = g * ∑ k ∈ Sel U v f p, w k * v k

lemma sel_mono {U : Finset ι} {v : ι → ℝ} {f p p' : ℝ} (hf : 0 ≤ 1 - f) (h : p ≤ p') :
    Sel U v f p ⊆ Sel U v f p' := by
  intro k hk
  simp only [Sel, mem_filter] at hk ⊢
  exact ⟨hk.1, hk.2.trans_le (mul_le_mul_of_nonneg_left h hf)⟩

/-- (i) Adding better units raises the average (cross-multiplied form). -/
lemma cross {U B' : Finset ι} {w v : ι → ℝ} {f q : ℝ} (hB' : B' ⊆ U)
    (hsub : Sel U v f q ⊆ B') (hw : ∀ k ∈ U, 0 ≤ w k) :
    (∑ k ∈ Sel U v f q, w k * v k) * ∑ k ∈ B', w k ≤
      (∑ k ∈ B', w k * v k) * ∑ k ∈ Sel U v f q, w k := by
  set B := Sel U v f q
  set c := (1 - f) * q
  have hBU : B ⊆ U := filter_subset _ _
  have s1 := sum_sdiff hsub (f := fun k => w k)
  have s2 := sum_sdiff hsub (f := fun k => w k * v k)
  have hb : ∑ k ∈ B, w k * v k ≤ c * ∑ k ∈ B, w k := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have := (mem_filter.1 hk).2
    have := hw k (hBU hk)
    nlinarith
  have hβ : c * ∑ k ∈ B' \ B, w k ≤ ∑ k ∈ B' \ B, w k * v k := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk' := mem_sdiff.1 hk
    have hkU := hB' hk'.1
    have : ¬ v k < c := fun h => hk'.2 (mem_filter.2 ⟨hkU, h⟩)
    have := hw k hkU
    nlinarith
  have ha : 0 ≤ ∑ k ∈ B, w k := sum_nonneg fun k hk => hw k (hBU hk)
  have hα : 0 ≤ ∑ k ∈ B' \ B, w k := sum_nonneg fun k hk => hw k (hB' (mem_sdiff.1 hk).1)
  rw [← s1, ← s2]
  nlinarith [mul_le_mul_of_nonneg_right hb hα, mul_le_mul_of_nonneg_right hβ ha]

lemma price_mono {U B' : Finset ι} {w v : ι → ℝ} {f q g : ℝ} (hg : 0 ≤ g) (hB' : B' ⊆ U)
    (hsub : Sel U v f q ⊆ B') (hw : ∀ k ∈ U, 0 < w k) (hne : (Sel U v f q).Nonempty) :
    price g w v (Sel U v f q) ≤ price g w v B' := by
  have hw0 : ∀ k ∈ U, 0 ≤ w k := fun k hk => (hw k hk).le
  have ha : 0 < ∑ k ∈ Sel U v f q, w k :=
    sum_pos (fun k hk => hw k (filter_subset _ _ hk)) hne
  have ha' : 0 < ∑ k ∈ B', w k := sum_pos (fun k hk => hw k (hB' hk)) (hne.mono hsub)
  unfold price
  rw [div_le_div_iff₀ ha ha']
  have := mul_le_mul_of_nonneg_left (cross hB' hsub hw0) hg
  nlinarith

lemma price_clear {B : Finset ι} {w v : ι → ℝ} {g : ℝ} (hpos : 0 < ∑ k ∈ B, w k) :
    price g w v B * ∑ k ∈ B, w k = g * ∑ k ∈ B, w k * v k := by
  unfold price
  field_simp

/-- (ii) With `g (1 − f) > 1` a pooling equilibrium with trade exists, and there is a largest one. -/
theorem exists_largest {U : Finset ι} (hU : U.Nonempty) {w v : ι → ℝ} (hw : ∀ k ∈ U, 0 < w k)
    (hv : ∀ k ∈ U, 0 < v k) {f g : ℝ} (hg : 0 < g) (hgf : 1 < g * (1 - f)) :
    ∃ p, IsEq U w v f g p ∧
      ∀ p', IsEq U w v f g p' → Sel U v f p' ⊆ Sel U v f p ∧ p' ≤ p := by
  have hf : 0 < 1 - f := by
    by_contra h
    push Not at h
    nlinarith
  let T : Finset ι → Finset ι := fun B => Sel U v f (price g w v B)
  let F := U.powerset.filter fun B => B.Nonempty ∧ (∃ q, B = Sel U v f q) ∧ B ⊆ T B
  -- the starting set
  obtain ⟨k0, hk0, hmin⟩ := exists_min_image U v hU
  have hB0 : Sel U v f (g * v k0) ∈ F := by
    have hk0B : k0 ∈ Sel U v f (g * v k0) := by
      refine mem_filter.2 ⟨hk0, ?_⟩
      have := hv k0 hk0
      nlinarith
    refine mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), ⟨k0, hk0B⟩, ⟨_, rfl⟩, ?_⟩
    apply sel_mono hf.le
    have ha : 0 < ∑ k ∈ Sel U v f (g * v k0), w k :=
      sum_pos (fun k hk => hw k (filter_subset _ _ hk)) ⟨k0, hk0B⟩
    have hb : v k0 * ∑ k ∈ Sel U v f (g * v k0), w k ≤ ∑ k ∈ Sel U v f (g * v k0), w k * v k := by
      rw [mul_sum]
      refine sum_le_sum fun k hk => ?_
      have := hmin k (filter_subset _ _ hk)
      have := hw k (filter_subset _ _ hk)
      nlinarith
    unfold price
    rw [le_div_iff₀ ha]
    nlinarith
  obtain ⟨B, hBF, hmax⟩ := exists_max_image F card ⟨_, hB0⟩
  obtain ⟨hBU, hBne, ⟨q, hBq⟩, hBT⟩ := by
    have := mem_filter.1 hBF
    exact ⟨mem_powerset.1 this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  set p := price g w v B with hp
  -- `T B` is again in `F`
  have hTF : T B ∈ F := by
    refine mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), hBne.mono hBT, ⟨_, rfl⟩, ?_⟩
    apply sel_mono hf.le
    have h1 : Sel U v f q ⊆ T B := hBq ▸ hBT
    have := price_mono hg.le (filter_subset _ _) h1 hw (hBq ▸ hBne)
    rw [← hBq] at this
    exact this
  have hEq : T B = B := (eq_of_subset_of_card_le hBT (hmax _ hTF)).symm
  have hpos : 0 < ∑ k ∈ B, w k := sum_pos (fun k hk => hw k (hBU hk)) hBne
  have hppos : 0 < p := by
    have : 0 < ∑ k ∈ B, w k * v k :=
      sum_pos (fun k hk => mul_pos (hw k (hBU hk)) (hv k (hBU hk))) hBne
    rw [hp]; unfold price; positivity
  have hSel : Sel U v f p = B := hEq
  refine ⟨p, ⟨hppos, hSel ▸ hBne, by rw [hSel]; exact price_clear hpos⟩, ?_⟩
  intro p' ⟨hp'0, hne', hclr⟩
  set A := Sel U v f p'
  have hApos : 0 < ∑ k ∈ A, w k := sum_pos (fun k hk => hw k (filter_subset _ _ hk)) hne'
  have hpA : price g w v A = p' := by
    unfold price
    rw [div_eq_iff hApos.ne']
    linarith
  have hAF : A ∈ F := by
    refine mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), hne', ⟨_, rfl⟩, ?_⟩
    show A ⊆ Sel U v f (price g w v A)
    rw [hpA]
  have hAB : A ⊆ B := by
    rcases le_total p' p with h | h
    · rw [← hSel]; exact sel_mono hf.le h
    · have h1 : B ⊆ A := hSel ▸ sel_mono hf.le h
      rw [eq_of_subset_of_card_le h1 (hmax _ hAF)]
  refine ⟨hSel ▸ hAB, ?_⟩
  have := price_mono hg.le hBU hAB hw hne'
  rw [hpA] at this
  exact this

/-- (iii) Resale at every date at the largest equilibrium; the price path is unique. -/
theorem resale_path (U : ℕ → Finset ι) (hU : ∀ t, (U t).Nonempty) (w v : ℕ → ι → ℝ)
    (hw : ∀ t, ∀ k ∈ U t, 0 < w t k) (hv : ∀ t, ∀ k ∈ U t, 0 < v t k) (f g : ℕ → ℝ)
    (hg : ∀ t, 0 < g t) (hgf : ∀ t, 1 < g t * (1 - f t)) :
    ∃! P : ℕ → ℝ, ∀ t, IsEq (U t) (w t) (v t) (f t) (g t) (P t) ∧
      ∀ p', IsEq (U t) (w t) (v t) (f t) (g t) p' → p' ≤ P t := by
  choose P hP using fun t => exists_largest (hU t) (hw t) (hv t) (hg t) (hgf t)
  refine ⟨P, fun t => ⟨(hP t).1, fun p' h => ((hP t).2 p' h).2⟩, ?_⟩
  intro Q hQ
  funext t
  exact le_antisymm ((hP t).2 _ (hQ t).1).2 ((hQ t).2 _ (hP t).1)

end LemonsActive

end

#print axioms LemonsActive.exists_largest
#print axioms LemonsActive.resale_path
