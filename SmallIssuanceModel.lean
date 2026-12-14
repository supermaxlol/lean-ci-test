import FrechetLink
import CohortBox
import PathUniquenessGeneral

/-! Stage 573: uniqueness for small issuance, for the cohort system itself (finding 52, assembled).

Stages 564, 565, 566, 570 give the abstract steps. Here they are put together for the map `Φ` of stage 570, in
class form: `m` patience classes, `B` positive and strictly increasing, initial weights `π ≥ 0` with positive
total, and multiplicities `n j ≥ 1` (so `w j = n j`).

(i) `zero_isFix`: a positive zero of `Φ (·, e)` solves stage 565's system for the household economy with
`n j` households in class `j`, each with weight `π j / n j` (households `Σ j : Fin m, Fin (n j)`).
(ii) `box_unif`: for `e ∈ [0,1]` every positive zero lies in one box `[m₀, M₀]^{N+1}` with `m₀ > 0`
(stage 565's bounds, made uniform in `e`: `M(e) ≤ M(1)` and `cl` is antitone in `M`).
(iii) `to_noiss`: at `e = 0` a positive zero is a solution of stage 364's no-issuance system, so it is unique
(stage 558–560, `unique_fix_general`).
(iv) `unique_small_issuance_model`: given one positive zero `ρ` at `e = 0`, there is `ē > 0` such that for
every `e ∈ [0, ē)` the system has at most one positive solution.

Status: PROVED (class form; Lean-clean 2026-11-29). The household sorting and the link to stage 364's
economy are stage 578 (`SmallIssuanceEconomy`). -/
noncomputable section
open Finset FrechetLink

namespace SmallIssuanceModel

variable {N m : ℕ}

/-- Households of the class economy: `n j` copies of class `j`. -/
abbrev Hs (m : ℕ) (n : ℕ → ℕ) := Σ j : Fin m, Fin (n j)

theorem sum_sigma_fin (n : ℕ → ℕ) (f : ℕ → ℝ) :
    ∑ h : Hs m n, f h.1 = ∑ j ∈ range m, (n j : ℝ) * f j := by
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun j => (n j : ℝ) * f j)]
  refine sum_congr rfl fun j _ => ?_
  simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem T_eq : CohortBox.T = CohortNondegenerate.T := by
  funext N b ρ t; rfl

theorem ext_fin (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ext x i = x i := by
  rw [ext_lt x i.2]

/-- (i) Positive zeros solve stage 565's household system. -/
theorem zero_isFix {B π : ℕ → ℝ} {n : ℕ → ℕ} (hn : ∀ j < m, 0 < n j) {p e : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : ∀ i, 0 < x i)
    (hz : Φ N m B π (fun j => (n j : ℝ)) p (x, e) = 0) :
    CohortBox.IsFix N (fun h : Hs m n => π h.1 / n h.1) (fun h => B h.1) p e (ext x) := by
  have hc : ∀ i : Fin (N + 1), Φ N m B π (fun j => (n j : ℝ)) p (x, e) i = 0 := fun i =>
    congrFun hz i
  refine ⟨?_, fun k hk => by rw [ext_lt x (by omega)]; exact hx _, ?_⟩
  · have h0 := hc 0
    simp only [Φ, Fin.val_zero, ite_true] at h0
    rw [ext_lt x (Nat.succ_pos N)]
    have : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = 0 := rfl
    rw [this]; linarith
  · intro t ht1 htN
    have ht := hc ⟨t, by omega⟩
    simp only [Φ] at ht
    rw [ite_eq_right (by omega)] at ht
    unfold CohortBox.RHS
    rw [T_eq]
    have A : ∑ h : Hs m n, π h.1 / n h.1 * (CohortNondegenerate.T N (B h.1) (ext x) t
        / CohortNondegenerate.T N (B h.1) (ext x) 0)
        = ∑ j ∈ range m, π j * (CohortNondegenerate.T N (B j) (ext x) t
          / CohortNondegenerate.T N (B j) (ext x) 0) := by
      rw [sum_sigma_fin n (fun j => π j / n j * (CohortNondegenerate.T N (B j) (ext x) t
        / CohortNondegenerate.T N (B j) (ext x) 0))]
      refine sum_congr rfl fun j hj => ?_
      have hn0 : (n j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hn j (mem_range.1 hj)).ne'
      rw [← mul_assoc]
      congr 1
      field_simp
    have C : ∑ l ∈ Ico 1 t, ext x l ^ p * ∑ h : Hs m n, CohortNondegenerate.T N (B h.1) (ext x) t
        / CohortNondegenerate.T N (B h.1) (ext x) l
        = ∑ l ∈ Ico 1 t, ext x l ^ p * ∑ j ∈ range m, (n j : ℝ) * (CohortNondegenerate.T N (B j) (ext x) t
          / CohortNondegenerate.T N (B j) (ext x) l) :=
      sum_congr rfl fun l _ => by
        rw [sum_sigma_fin n (fun j => CohortNondegenerate.T N (B j) (ext x) t
          / CohortNondegenerate.T N (B j) (ext x) l)]
    rw [A, C]
    linarith

/-- `cl` is antitone in the bound `M`. -/
theorem cl_anti {H : Type*} [Fintype H] {π bh : H → ℝ} (hb : ∀ h, 0 < bh h) (hπ : ∀ h, 0 ≤ π h)
    {M1 M2 : ℝ} (h1 : 0 < M1) (h12 : M1 ≤ M2) : CohortBox.cl N π bh M2 ≤ CohortBox.cl N π bh M1 := by
  unfold CohortBox.cl
  refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (hπ h)
  have hS : 0 < ∑ k ∈ range (N + 1), bh h ^ k :=
    sum_pos (fun k _ => pow_pos (hb h) k) ⟨0, mem_range.2 (Nat.succ_pos _)⟩
  exact div_le_div_of_nonneg_left (pow_pos (hb h) N).le (mul_pos h1 hS)
    (mul_le_mul_of_nonneg_right h12 hS.le)

theorem g_mono {p c1 c : ℝ} (hp : 1 < p) (h1 : 0 < c1) (h : c1 ≤ c) :
    (c1 * c1 ^ (p - 1)⁻¹) ^ p⁻¹ ≤ (c * c ^ (p - 1)⁻¹) ^ p⁻¹ := by
  have hq : 0 ≤ (p - 1)⁻¹ := inv_nonneg.2 (by linarith)
  exact Real.rpow_le_rpow (mul_nonneg h1.le (Real.rpow_nonneg h1.le _))
    (mul_le_mul h (Real.rpow_le_rpow h1.le h hq) (Real.rpow_nonneg h1.le _) (h1.le.trans h))
    (inv_nonneg.2 (by linarith))

/-- (ii) One box for all positive zeros with `e ∈ [0,1]`. -/
theorem box_unif {B π : ℕ → ℝ} {n : ℕ → ℕ} {p : ℝ} (hp : 1 < p) (hN : 1 ≤ N)
    (hB : ∀ j < m, 0 < B j) (hπ : ∀ j < m, 0 ≤ π j) (hπp : 0 < ∑ j ∈ range m, π j)
    (hn : ∀ j < m, 0 < n j) :
    ∃ m₀ > 0, ∃ M₀, ∀ x : Fin (N + 1) → ℝ, ∀ e, 0 ≤ e → e ≤ 1 → (∀ i, 0 < x i) →
      Φ N m B π (fun j => (n j : ℝ)) p (x, e) = 0 → ∀ i, m₀ ≤ x i ∧ x i ≤ M₀ := by
  set πh : Hs m n → ℝ := fun h => π h.1 / n h.1 with hπhdef
  set bh : Hs m n → ℝ := fun h => B h.1 with hbhdef
  have hbh : ∀ h, 0 < bh h := fun h => hB h.1 h.1.2
  have hπh : ∀ h, 0 ≤ πh h := fun h => div_nonneg (hπ _ h.1.2) (Nat.cast_nonneg _)
  have hW : ∑ h, πh h = ∑ j ∈ range m, π j := by
    rw [hπhdef, sum_sigma_fin n (fun j => π j / n j)]
    refine sum_congr rfl fun j hj => ?_
    have hn0 : (n j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hn j (mem_range.1 hj)).ne'
    field_simp
  have hWp : 0 < ∑ h, πh h := hW ▸ hπp
  set W := ∑ h, πh h with hWdef
  set M0 := max 1 W * (1 + (Fintype.card (Hs m n) : ℝ)) ^ N with hM0def
  have hcard : (0 : ℝ) ≤ Fintype.card (Hs m n) := Nat.cast_nonneg _
  have hMe : ∀ e, 0 ≤ e → e ≤ 1 →
      0 < max 1 W * (1 + e * Fintype.card (Hs m n)) ^ N ∧
      max 1 W * (1 + e * Fintype.card (Hs m n)) ^ N ≤ M0 := fun e he0 he1 => by
    have h1 : 0 < 1 + e * (Fintype.card (Hs m n) : ℝ) :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg he0 hcard)
    have hmax : 0 < max 1 W := lt_of_lt_of_le one_pos (le_max_left _ _)
    refine ⟨mul_pos hmax (pow_pos h1 N), mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h1.le (by nlinarith) N) hmax.le⟩
  have hM0 : 0 < M0 := lt_of_lt_of_le (hMe 0 le_rfl zero_le_one).1 (hMe 0 le_rfl zero_le_one).2
  set c1 := CohortBox.cl N πh bh M0 with hc1def
  have hc1 : 0 < c1 := CohortBox.cl_pos hbh hπh hWp hM0
  refine ⟨min 1 ((c1 * c1 ^ (p - 1)⁻¹) ^ p⁻¹),
    lt_min one_pos (Real.rpow_pos_of_pos (mul_pos hc1 (Real.rpow_pos_of_pos hc1 _)) _), M0, ?_⟩
  intro x e he0 he1 hx hzx i
  have hf := zero_isFix hn hx hzx
  have hiN : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.2
  rw [← ext_fin x i]
  refine ⟨?_, (CohortBox.le_M hbh hπh le_rfl he0 hp hf hiN).trans (hMe e he0 he1).2⟩
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · rw [h0, hf.1]; exact min_le_left _ _
  · obtain ⟨-, hlb⟩ := CohortBox.lower_box hbh hπh le_rfl hWp he0 hp hf hN hpos hiN
    refine le_trans (min_le_right _ _) (le_trans (g_mono hp hc1 ?_) hlb)
    exact cl_anti hbh hπh (hMe e he0 he1).1 (hMe e he0 he1).2

/-- (iii) At `e = 0` stage 565's system is stage 364's no-issuance system. -/
theorem to_noiss {H : Type*} [Fintype H] {π bh : H → ℝ} {p : ℝ} (hp : 0 < p) {ρ : ℕ → ℝ}
    (hf : CohortBox.IsFix N π bh p 0 ρ) :
    PathUniquenessNoIssuance.IsFix N π (fun h k => bh h ^ k) p⁻¹ ρ := by
  obtain ⟨h0, hρ, hfix⟩ := hf
  refine ⟨h0, hρ, fun t ht1 htN => ?_⟩
  have h := hfix t ht1 htN
  unfold CohortBox.RHS at h
  rw [zero_mul, add_zero] at h
  have hG : PathUniquenessNoIssuance.G N π (fun h k => bh h ^ k) ρ t
      = ∑ h, π h * (CohortBox.T N (bh h) ρ t / CohortBox.T N (bh h) ρ 0) := rfl
  rw [hG, ← h, Real.rpow_rpow_inv (hρ t htN).le hp.ne']

/-- (iv) Uniqueness of the positive solution for all small issuance levels. -/
theorem unique_small_issuance_model {B π : ℕ → ℝ} {n : ℕ → ℕ} {p : ℝ} (hp : 1 < p) (hN : 1 ≤ N)
    (hB : ∀ j < m, 0 < B j) (hBm : ∀ i j, i < j → j < m → B i < B j)
    (hπ : ∀ j < m, 0 ≤ π j) (hπp : 0 < ∑ j ∈ range m, π j) (hn : ∀ j < m, 0 < n j)
    {ρ : Fin (N + 1) → ℝ} (hρ : ∀ i, 0 < ρ i)
    (hz : Φ N m B π (fun j => (n j : ℝ)) p (ρ, 0) = 0) :
    ∃ ē > 0, ∀ e, 0 ≤ e → e < ē → ∀ x y : Fin (N + 1) → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
      Φ N m B π (fun j => (n j : ℝ)) p (x, e) = 0 →
      Φ N m B π (fun j => (n j : ℝ)) p (y, e) = 0 → x = y := by
  obtain ⟨Φ', hS, c, hc, hA⟩ := frechet_link (w := fun j => (n j : ℝ)) hp hB hBm hπ hρ hz
  obtain ⟨m₀, hm₀, M₀, hbox⟩ := box_unif (n := n) hp hN hB hπ hπp hn
  set K : Set (Fin (N + 1) → ℝ) := Set.pi Set.univ fun _ => Set.Icc m₀ M₀ with hKdef
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hKpos : ∀ x ∈ K, ∀ i, 0 < x i := fun x hx i => lt_of_lt_of_le hm₀ (hx i (Set.mem_univ _)).1
  have inK : ∀ x : Fin (N + 1) → ℝ, ∀ e, 0 ≤ e → e ≤ 1 → (∀ i, 0 < x i) →
      Φ N m B π (fun j => (n j : ℝ)) p (x, e) = 0 → x ∈ K :=
    fun x e he0 he1 hx hzx i _ => hbox x e he0 he1 hx hzx i
  have hcont : ContinuousOn (Φ N m B π (fun j => (n j : ℝ)) p) (K ×ˢ Set.Icc (0 : ℝ) 1) :=
    fun q hq => (cd_Φ hB (hKpos q.1 hq.1) q.2).continuousAt.continuousWithinAt
  have hp0 : 0 < p := by linarith
  have h0 : ∀ x ∈ K, Φ N m B π (fun j => (n j : ℝ)) p (x, 0) = 0 → x = ρ := by
    intro x hxK hzx
    have hfx := to_noiss hp0 (zero_isFix hn (hKpos x hxK) hzx)
    have hfρ := to_noiss hp0 (zero_isFix hn hρ hz)
    have hκ1 : p⁻¹ < 1 := by rw [inv_eq_one_div, div_lt_one hp0]; exact hp
    have hu := PathUniquenessGeneral.unique_fix_general N _ _
      (fun h : Hs m n => hB h.1 h.1.2) (fun h => div_nonneg (hπ _ h.1.2) (Nat.cast_nonneg _))
      p⁻¹ (inv_pos.2 hp0) hκ1 _ _ hfρ hfx
    funext i
    have := hu i (Nat.lt_succ_iff.1 i.2)
    rwa [ext_fin, ext_fin] at this
  obtain ⟨ē, hē, huniq⟩ := SmallIssuance.unique_small_issuance_in hS hc hA hK hcont h0
  refine ⟨min ē 1, lt_min hē one_pos, fun e he0 he x y hx hy hzx hzy => ?_⟩
  have he1 : e ≤ 1 := (lt_of_lt_of_le he (min_le_right _ _)).le
  exact huniq e he0 (lt_of_lt_of_le he (min_le_left _ _)) x (inK x e he0 he1 hx hzx)
    y (inK y e he0 he1 hy hzy) hzx hzy

end SmallIssuanceModel

end

#print axioms SmallIssuanceModel.zero_isFix
#print axioms SmallIssuanceModel.box_unif
#print axioms SmallIssuanceModel.unique_small_issuance_model
