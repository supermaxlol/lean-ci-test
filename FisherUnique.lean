import MixedFisher

/-! Stage 662 (draft): uniqueness in the markets of stages 659 and 661.

Stage 659 (risk neutral) and 661 (mixed risk attitudes) built an equilibrium from the Eisenberg–Gale maximiser and
left uniqueness open. Here `Eqm B M x q` is ANY competitive equilibrium (prices positive, markets clear, budgets
bind, each holding is optimal among affordable holdings, values positive), not only the one built there.

(i)   `ratio_le`: homogeneity alone gives `M k z / M k (x k) ≤ q·z / B k` for every `z ≥ 0`.
(ii)  `eqm_maximises`: every equilibrium allocation maximises the Eisenberg–Gale objective
      (`log a − log b ≤ a/b − 1`, then (i), then clearing `Σ B = Σ q`).
(iii) `values_unique`: with concave `M k`, all equilibria give every household the SAME certainty equivalent
      (midpoint plus strict concavity of `log`).
(iv)  `linear_price`, `prices_unique`: in the linear (risk-neutral) case `q j = max_k B k v k j / u k`, so
      equilibrium prices are unique too.

Not claimed: price uniqueness for general concave `M` (true for CRRA by a dual argument on paper, not formalised);
uniqueness of the allocation (it need not be unique: households with identical linear values can swap).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Set Finset

namespace FisherUnique
open MixedFisher

variable {ι J : Type*} [Fintype ι] [Fintype J] [Nonempty ι]

/-- A competitive equilibrium. -/
def Eqm (B : ι → ℝ) (M : ι → (J → ℝ) → ℝ) (x : ι → J → ℝ) (q : J → ℝ) : Prop :=
  Feas x ∧ (∀ j, 0 < q j) ∧ (∀ j, ∑ k, x k j = 1) ∧ (∀ k, ∑ j, q j * x k j = B k) ∧
    (∀ k, 0 < M k (x k)) ∧ ∀ k, ∀ z ∈ C, ∑ j, q j * z j ≤ B k → M k z ≤ M k (x k)

variable {B : ι → ℝ} {M : ι → (J → ℝ) → ℝ}

omit [Fintype ι] [Fintype J] [Nonempty ι] in
/-- Homogeneity at zero. -/
lemma M_zero (hhom : ∀ k z (t : ℝ), z ∈ C → 0 < t → M k (t • z) = t * M k z) (k : ι) :
    M k (0 : J → ℝ) = 0 := by
  have h := hhom k 0 2 (fun _ => le_rfl) two_pos
  rw [smul_zero] at h
  linarith

omit [Nonempty ι] in
/-- (i) Value per unit of budget. -/
theorem ratio_le (hhom : ∀ k z (t : ℝ), z ∈ C → 0 < t → M k (t • z) = t * M k z) (hB : ∀ k, 0 < B k)
    {x : ι → J → ℝ} {q : J → ℝ} (he : Eqm B M x q) (k : ι) {z : J → ℝ} (hz : z ∈ C) :
    M k z / M k (x k) ≤ (∑ j, q j * z j) / B k := by
  obtain ⟨-, hq, -, -, hu, hopt⟩ := he
  set c := ∑ j, q j * z j
  have hc0 : 0 ≤ c := sum_nonneg fun j _ => mul_nonneg (hq j).le (hz j)
  rcases hc0.lt_or_eq with hc | hc
  · have hzs : (B k / c) • z ∈ (C : Set (J → ℝ)) := fun j => by
      simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (div_pos (hB k) hc).le (hz j)
    have hbud : ∑ j, q j * ((B k / c) • z) j ≤ B k := by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show ∑ j, q j * (B k / c * z j) = B k / c * c by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring]
      rw [div_mul_cancel₀ _ hc.ne']
    have h1 := hopt k _ hzs hbud
    rw [hhom k z _ hz (div_pos (hB k) hc)] at h1
    rw [div_le_div_iff₀ (hu k) (hB k)]
    have : M k z * B k ≤ c * M k (x k) := by
      have := mul_le_mul_of_nonneg_left h1 hc.le
      rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at this
      linarith
    linarith
  · have hz0 : z = 0 := funext fun j => by
      have hsum : ∀ j ∈ Finset.univ, q j * z j = 0 := (sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hq j).le (hz j)).1 hc.symm
      rcases mul_eq_zero.1 (hsum j (Finset.mem_univ j)) with h | h
      · exact absurd h (hq j).ne'
      · exact h
    rw [hz0, M_zero hhom, zero_div, ← hc, zero_div]

omit [Nonempty ι] in
/-- (ii) Every equilibrium allocation maximises the Eisenberg–Gale objective. -/
theorem eqm_maximises (hhom : ∀ k z (t : ℝ), z ∈ C → 0 < t → M k (t • z) = t * M k z) (hB : ∀ k, 0 < B k)
    {x : ι → J → ℝ} {q : J → ℝ} (he : Eqm B M x q) {y : ι → J → ℝ} (hy : Feas y)
    (hpos : ∀ k, 0 < M k (y k)) : F B M y ≤ F B M x := by
  have hu := he.2.2.2.2.1
  have hq := he.2.1
  -- term by term
  have hterm : ∀ k, B k * Real.log (M k (y k)) - B k * Real.log (M k (x k)) ≤ ∑ j, q j * y k j - B k := by
    intro k
    have hl : Real.log (M k (y k)) - Real.log (M k (x k)) ≤ M k (y k) / M k (x k) - 1 := by
      rw [← Real.log_div (hpos k).ne' (hu k).ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hpos k) (hu k))
    have hr := ratio_le hhom hB he k (hy.1 k)
    have := mul_le_mul_of_nonneg_left (hl.trans (sub_le_sub_right hr 1)) (hB k).le
    rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ (hB k).ne'] at this
    linarith
  have hsum := sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm k
  rw [sum_sub_distrib, sum_sub_distrib] at hsum
  -- total spending on `y` is at most total spending on `x`, which is `Σ B`
  have hY : ∑ k, ∑ j, q j * y k j ≤ ∑ k, B k := by
    calc ∑ k, ∑ j, q j * y k j = ∑ j, q j * ∑ k, y k j := by
          rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [mul_sum]
      _ ≤ ∑ j, q j * 1 := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy.2 j) (hq j).le
      _ = ∑ j, q j * ∑ k, x k j := by simp only [he.2.2.1]
      _ = ∑ k, ∑ j, q j * x k j := by rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [mul_sum]
      _ = ∑ k, B k := sum_congr rfl fun k _ => he.2.2.2.1 k
  unfold F
  linarith

omit [Nonempty ι] in
/-- (iii) Equilibrium values are unique. -/
theorem values_unique (hhom : ∀ k z (t : ℝ), z ∈ C → 0 < t → M k (t • z) = t * M k z)
    (hconc : ∀ k, ConcaveOn ℝ C (M k)) (hB : ∀ k, 0 < B k)
    {x x' : ι → J → ℝ} {q q' : J → ℝ} (he : Eqm B M x q) (he' : Eqm B M x' q') (k : ι) :
    M k (x k) = M k (x' k) := by
  by_contra hne
  have hu := he.2.2.2.2.1
  have hu' := he'.2.2.2.2.1
  set m : ι → J → ℝ := fun i => (1 / 2 : ℝ) • x i + (1 / 2 : ℝ) • x' i
  have hmC : ∀ i, m i ∈ (C : Set (J → ℝ)) := fun i j => by
    simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [he.1.1 i j, he'.1.1 i j]
  have hm : Feas m := ⟨hmC, fun j => by
    simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    linarith [he.1.2 j, he'.1.2 j]⟩
  have hMm : ∀ i, 1 / 2 * M i (x i) + 1 / 2 * M i (x' i) ≤ M i (m i) := fun i => by
    have := (hconc i).2 (he.1.1 i) (he'.1.1 i) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    exact this
  have hmpos : ∀ i, 0 < M i (m i) := fun i => lt_of_lt_of_le (by linarith [hu i, hu' i]) (hMm i)
  -- log of the midpoint value beats the average of logs, strictly at `k`
  have hlog : ∀ i, 1 / 2 * Real.log (M i (x i)) + 1 / 2 * Real.log (M i (x' i)) ≤ Real.log (M i (m i)) :=
    fun i => by
      have h := (strictConcaveOn_log_Ioi.concaveOn).2 (mem_Ioi.2 (hu i)) (mem_Ioi.2 (hu' i))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at h
      exact h.trans (Real.log_le_log (by linarith [hu i, hu' i]) (hMm i))
  have hlogk : 1 / 2 * Real.log (M k (x k)) + 1 / 2 * Real.log (M k (x' k)) < Real.log (M k (m k)) := by
    have h := strictConcaveOn_log_Ioi.2 (mem_Ioi.2 (hu k)) (mem_Ioi.2 (hu' k)) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    exact h.trans_le (Real.log_le_log (by linarith [hu k, hu' k]) (hMm k))
  have hstrict : 1 / 2 * F B M x + 1 / 2 * F B M x' < F B M m := by
    unfold F
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_lt_sum (fun i _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left (hlog i) (hB i).le]
    · nlinarith [mul_lt_mul_of_pos_left hlogk (hB k)]
  have h1 := eqm_maximises hhom hB he hm hmpos
  have h2 := eqm_maximises hhom hB he' hm hmpos
  linarith

/-! (iv) The linear (risk-neutral) case: prices are determined by values. -/

/-- Linear certainty equivalents. -/
def Lin (v : ι → J → ℝ) : ι → (J → ℝ) → ℝ := fun k z => ∑ j, v k j * z j

omit [Nonempty ι] in
/-- (iv) Each price is at least every household's weighted marginal value. -/
theorem linear_ge {v : ι → J → ℝ} (hB : ∀ k, 0 < B k)
    {x : ι → J → ℝ} {q : J → ℝ} (he : Eqm B (Lin v) x q) (k : ι) (j : J) :
    B k * v k j / Lin v k (x k) ≤ q j := by
  obtain ⟨hx, hq, hcl, hsp, hu, hopt⟩ := he
  classical
  set z : J → ℝ := fun l => if l = j then B k / q j else 0
  have hz : z ∈ (C : Set (J → ℝ)) := fun l => by
    simp only [z]; split_ifs
    · exact (div_pos (hB k) (hq j)).le
    · exact le_rfl
  have hbud : ∑ l, q l * z l ≤ B k := by
    simp only [z, mul_ite, mul_zero, sum_ite_eq', Finset.mem_univ, ite_true]
    rw [mul_div_cancel₀ _ (hq j).ne']
  have h := hopt k z hz hbud
  have hLz : Lin v k z = v k j * (B k / q j) := by
    simp only [Lin, z, mul_ite, mul_zero, sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hLz] at h
  rw [div_le_iff₀ (hu k)]
  have := mul_le_mul_of_nonneg_left h (hq j).le
  rw [show q j * (v k j * (B k / q j)) = B k * v k j by
    rw [mul_left_comm, mul_div_cancel₀ _ (hq j).ne', mul_comm]] at this
  linarith

/-- (iv) Each price is the largest weighted marginal value. -/
theorem linear_price {v : ι → J → ℝ} (hB : ∀ k, 0 < B k)
    {x : ι → J → ℝ} {q : J → ℝ} (he : Eqm B (Lin v) x q) (j : J) :
    q j = univ.sup' univ_nonempty fun k => B k * v k j / Lin v k (x k) := by
  have hge := linear_ge hB he
  obtain ⟨hx, hq, hcl, hsp, hu, hopt⟩ := he
  obtain ⟨k, hk⟩ : ∃ k, 0 < x k j := by
    by_contra h
    push Not at h
    have : ∑ k, x k j ≤ 0 := sum_nonpos fun k _ => h k
    linarith [hcl j]
  -- spending identity: `Σ_l (q l − B k v k l / u k) x k l = B k − B k = 0`
  have hzero : ∑ l, (q l - B k * v k l / Lin v k (x k)) * x k l = 0 := by
    have h1 : ∑ l, B k * v k l / Lin v k (x k) * x k l = B k := by
      have : ∑ l, B k * v k l / Lin v k (x k) * x k l = B k / Lin v k (x k) * Lin v k (x k) := by
        simp only [Lin, mul_sum]; exact sum_congr rfl fun l _ => by ring
      rw [this, div_mul_cancel₀ _ (hu k).ne']
    simp only [sub_mul, sum_sub_distrib, hsp k, h1, sub_self]
  have hnn : ∀ l ∈ Finset.univ, 0 ≤ (q l - B k * v k l / Lin v k (x k)) * x k l := fun l _ =>
    mul_nonneg (sub_nonneg.2 (hge k l)) (hx.1 k l)
  have hj := (sum_eq_zero_iff_of_nonneg hnn).1 hzero j (Finset.mem_univ j)
  have heq : q j = B k * v k j / Lin v k (x k) := by
    rcases mul_eq_zero.1 hj with h | h
    · linarith
    · exact absurd h hk.ne'
  rw [heq]
  refine le_antisymm (le_sup' (fun k => B k * v k j / Lin v k (x k)) (Finset.mem_univ k)) (sup'_le _ _ fun k' _ => ?_)
  rw [← heq]; exact hge k' j

/-- (iv) Equilibrium prices of the risk-neutral market are unique. -/
theorem prices_unique {v : ι → J → ℝ} (_hv : ∀ k j, 0 ≤ v k j) (hB : ∀ k, 0 < B k)
    {x x' : ι → J → ℝ} {q q' : J → ℝ} (he : Eqm B (Lin v) x q) (he' : Eqm B (Lin v) x' q') : q = q' := by
  have hhom : ∀ k z (t : ℝ), z ∈ (C : Set (J → ℝ)) → 0 < t → Lin v k (t • z) = t * Lin v k z :=
    fun k z t _ _ => by simp only [Lin, Pi.smul_apply, smul_eq_mul, mul_sum]; exact sum_congr rfl fun j _ => by ring
  have hconc : ∀ k, ConcaveOn ℝ C (Lin v k) := fun k => by
    refine ⟨fun a ha b hb s t hs ht hst j => ?_, fun a _ b _ s t _ _ _ => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [ha j, hb j]
    · simp only [Lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
      exact le_of_eq (sum_congr rfl fun j _ => by ring)
  have hu : ∀ k, Lin v k (x k) = Lin v k (x' k) := values_unique hhom hconc hB he he'
  funext j
  rw [linear_price hB he j, linear_price hB he' j]
  simp only [hu]

end FisherUnique

end

#print axioms FisherUnique.eqm_maximises
#print axioms FisherUnique.values_unique
#print axioms FisherUnique.prices_unique
