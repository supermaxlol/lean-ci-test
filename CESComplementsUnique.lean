import CESComplements

/-! Stage 471 (draft): uniqueness of the multi-issue CES equilibrium for gross complements.

Stage 429 proved uniqueness for `σ ≥ 1` through gross substitutes. That argument does not
apply for `σ < 1`. Here a different argument is used. At an equilibrium spending on issue `j`
equals its proceeds:
`q_j · s_j(q_j) = W a_j q_j^(1−σ) / Den(q)`, with `Den(q) = Σ_k a_k q_k^(1−σ)`. Dividing by
`q_j^(1−σ)` gives `G_j(q_j) = a_j λ(q)` with `G_j(x) = x^σ · s_j(x)` and `λ(q) = W / Den(q)`.

(i) `G_strictMono`: for `σ > 0`, `G_j` is strictly increasing on positive prices.
(ii) `eq_G`: every equilibrium satisfies `G_j(q_j) = a_j λ(q)` for all `j`.
(iii) `lam_not_lt`: if `q, q'` are equilibria with `λ(q) < λ(q')`, every price is strictly
     higher at `q'`, so (as `1 − σ ≥ 0`) `Den(q) ≤ Den(q')` and `λ(q') ≤ λ(q)`: impossible.
(iv) `ces_unique_complements`: for `0 < σ ≤ 1` the equilibrium is unique.
(v) `ces_unique_pos`: with stage 429, the equilibrium is unique for every `σ > 0`.
(vi) `leontief_two_equilibria`: at `σ = 0` (perfect complements) uniqueness FAILS. With two
     issues, `θ = K = a = 1` and `W = 3`, both `q = (1, 2)` and `q = (2, 1)` are equilibria:
     both issues sell at capacity and only the total `Σ q_k` is pinned down.

Together with stages 431 and 446 (existence for every `σ ≥ 0`): for this CES model an
equilibrium exists for all `σ ≥ 0`, is unique for all `σ > 0`, and need not be unique at
`σ = 0`. -/
noncomputable section
open scoped BigOperators
open Set

namespace CESComplementsUnique
open JointProduction MultiIssueEquilibrium CrossPriceUniqueness

variable {J : Type*} [Fintype J]

/-- Proceeds per unit of `x^(1−σ)`: `x^σ · s(x)`. -/
def G (σ θ K x : ℝ) : ℝ := x ^ σ * supplyAt θ K x

theorem G_strictMono {σ θ K x y : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) (hK : 0 < K) (hx : 0 < x)
    (hxy : x < y) : G σ θ K x < G σ θ K y := by
  unfold G
  have hs := LogUniqueness.supply_pos hθ hK hx
  have hmono : supplyAt θ K x ≤ supplyAt θ K y := by
    unfold supplyAt
    exact min_le_min (mul_le_mul_of_nonneg_left hxy.le hθ.le) le_rfl
  have h1 : x ^ σ < y ^ σ := Real.rpow_lt_rpow hx.le hxy hσ
  have hy0 : 0 ≤ y ^ σ := Real.rpow_nonneg (hx.trans hxy).le _
  calc x ^ σ * supplyAt θ K x < y ^ σ * supplyAt θ K x := mul_lt_mul_of_pos_right h1 hs
    _ ≤ y ^ σ * supplyAt θ K y := mul_le_mul_of_nonneg_left hmono hy0

theorem eq_G [Nonempty J] {θ K : J → ℝ} {W σ : ℝ} {a q : J → ℝ} (ha : ∀ k, 0 < a k)
    (h : MultiJoint θ K (cesDemand W σ a) q) (j : J) :
    G σ (θ j) (K j) (q j) = a j * (W / cesDen σ a q) := by
  have hq := h.price_pos
  have hD := cesDen_pos (σ := σ) ha hq
  have hs : q j ^ σ ≠ 0 := (Real.rpow_pos_of_pos (hq j) _).ne'
  unfold G
  rw [← h.clears j]
  unfold cesDemand
  rw [Real.rpow_neg (hq j).le]
  field_simp

theorem lam_not_lt [Nonempty J] {θ K : J → ℝ} (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {W σ : ℝ} {a q q' : J → ℝ} (hW : 0 ≤ W) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (ha : ∀ k, 0 < a k)
    (h : MultiJoint θ K (cesDemand W σ a) q) (h' : MultiJoint θ K (cesDemand W σ a) q') :
    ¬ W / cesDen σ a q < W / cesDen σ a q' := by
  intro hlt
  have hq := h.price_pos
  have hq' := h'.price_pos
  have hup : ∀ j, q j < q' j := by
    intro j
    by_contra hn
    push Not at hn
    have hle : G σ (θ j) (K j) (q' j) ≤ G σ (θ j) (K j) (q j) := by
      rcases hn.lt_or_eq with hl | he
      · exact (G_strictMono hσ0 (hθ j) (hK j) (hq' j) hl).le
      · rw [he]
    rw [eq_G ha h j, eq_G ha h' j] at hle
    have := mul_lt_mul_of_pos_left hlt (ha j)
    linarith
  have hden : cesDen σ a q ≤ cesDen σ a q' := by
    unfold cesDen
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (ha k).le
    exact Real.rpow_le_rpow (hq k).le (hup k).le (by linarith)
  have hD := cesDen_pos (σ := σ) ha hq
  have := div_le_div_of_nonneg_left hW hD hden
  linarith

theorem ces_unique_complements [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j)
    (hK : ∀ j, 0 < K j) {W σ : ℝ} {a : J → ℝ} (hW : 0 ≤ W) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (ha : ∀ k, 0 < a k) {q q' : J → ℝ} (h : MultiJoint θ K (cesDemand W σ a) q)
    (h' : MultiJoint θ K (cesDemand W σ a) q') : q = q' := by
  have hL : W / cesDen σ a q = W / cesDen σ a q' :=
    le_antisymm (not_lt.mp (lam_not_lt hθ hK hW hσ0 hσ1 ha h' h))
      (not_lt.mp (lam_not_lt hθ hK hW hσ0 hσ1 ha h h'))
  funext j
  have hG : G σ (θ j) (K j) (q j) = G σ (θ j) (K j) (q' j) := by
    rw [eq_G ha h j, eq_G ha h' j, hL]
  rcases lt_trichotomy (q j) (q' j) with hl | he | hg
  · exact absurd hG (G_strictMono hσ0 (hθ j) (hK j) (h.price_pos j) hl).ne
  · exact he
  · exact absurd hG (G_strictMono hσ0 (hθ j) (hK j) (h'.price_pos j) hg).ne'

theorem ces_unique_pos [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {W σ : ℝ} {a : J → ℝ} (hW : 0 ≤ W) (hσ0 : 0 < σ) (ha : ∀ k, 0 < a k) {q q' : J → ℝ}
    (h : MultiJoint θ K (cesDemand W σ a) q) (h' : MultiJoint θ K (cesDemand W σ a) q') :
    q = q' := by
  rcases le_total σ 1 with hs | hs
  · exact ces_unique_complements θ K hθ hK hW hσ0 hs ha h h'
  · exact ces_unique θ K hθ hK hW hs ha h h'

/-- Perfect complements (`σ = 0`): two distinct equilibria. -/
theorem leontief_two_equilibria :
    MultiJoint (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) (cesDemand 3 0 (fun _ => 1)) ![1, 2] ∧
      MultiJoint (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) (cesDemand 3 0 (fun _ => 1)) ![2, 1] ∧
      (![1, 2] : Fin 2 → ℝ) ≠ ![2, 1] := by
  refine ⟨?_, ?_, fun he => by have := congrFun he 0; norm_num at this⟩ <;>
  · refine ⟨fun j => by fin_cases j <;> norm_num, fun j => supply_optimal one_pos one_pos
      (by fin_cases j <;> norm_num), fun j => ?_, fun j => funded one_pos one_pos
      (by fin_cases j <;> norm_num)⟩
    fin_cases j <;> norm_num [cesDemand, cesDen, supplyAt, Fin.sum_univ_two]

end CESComplementsUnique

end

#print axioms CESComplementsUnique.G_strictMono
#print axioms CESComplementsUnique.eq_G
#print axioms CESComplementsUnique.lam_not_lt
#print axioms CESComplementsUnique.ces_unique_complements
#print axioms CESComplementsUnique.ces_unique_pos
#print axioms CESComplementsUnique.leontief_two_equilibria
