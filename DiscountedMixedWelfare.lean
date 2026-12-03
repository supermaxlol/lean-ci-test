import MixedWelfarePath

/-!
# Stage 469: discounted infinite-horizon welfare under mixed payout rules

Setting of stages 463–464: a fraction `lam` of output is paid to contributors and `1 − lam`
pro rata to holdings; contributions buy new holdings, so the rule changes future shares.
Here date-`t` total surplus is discounted by `β ^ t` and summed over an infinite horizon.

Proved (no `sorry`):
* `W_formula`: discounted date-`t` surplus = `β^t·S(lam) − c(lam)·G₀·β^t·P_t²`.
* `W_bounds`: `β^t (S − c G₀) ≤ W_t ≤ β^t S`.
* `W_summable`: the infinite discounted sum exists for `0 ≤ β < 1`.
* `value_bounds`: `(S − c G₀)/(1 − β) ≤ Σ W_t ≤ S/(1 − β)`.
* `value_pro_rata`: with `lam = 1` the value is exactly `S(1)/(1 − β)`.
* `pro_rata_best`: for every `lam ∈ [0,1]`, discounted total surplus is at most the value
  under `lam = 1`.

Scope: this is total surplus (efficiency), not the distribution of payouts; stages 460, 465
and 466 show that the rule maximising total surplus need not be preferred by every household.
Not proved: closed form of `Σ β^t P_t²` for `0 < lam < 1`; risk-averse or non-quadratic
versions of the discounted sum (see 467, 468 for their one-date dynamics).
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace DiscountedMixedWelfare
open HoldingsFeedback MixedPayoutFeedback MixedWelfarePath

variable {H : Type*} [Fintype H] [Nonempty H]
variable {θ κ lam β : ℝ}

/-- Discounted total surplus at date `t`. -/
def W (θ κ lam β : ℝ) (u : H → ℝ) (t : ℕ) : ℝ :=
  β ^ t * msurplus θ κ lam ((step θ κ lam)^[t] u)

/-- Coefficient on the squared share gap. -/
def c (θ κ lam : ℝ) : ℝ := θ ^ 2 * (1 - lam) ^ 2 / (2 * κ)

omit [Nonempty H] in
theorem AD_facts (hθ : 0 < θ) (hκ : 0 < κ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    0 ≤ A θ κ lam ∧ A θ κ lam ≤ D H θ κ lam := by
  refine ⟨div_nonneg (mul_nonneg hθ.le (by linarith)) hκ.le, ?_⟩
  have : 0 ≤ (Fintype.card H : ℝ) * θ * lam / κ := by positivity
  unfold D A; linarith

omit [Nonempty H] in
theorem P_bounds {u : H → ℝ} (hN : 0 < ∑ j, u j) (hA : 0 ≤ A θ κ lam)
    (hAD : A θ κ lam ≤ D H θ κ lam) (t : ℕ) :
    0 ≤ P θ κ lam u t ∧ P θ κ lam u t ≤ 1 := by
  have hD : 0 ≤ D H θ κ lam := le_trans hA hAD
  have hf : ∀ s ∈ Finset.range t, 0 ≤ (∑ j, u j + (s : ℝ) * D H θ κ lam + A θ κ lam) /
      (∑ j, u j + (s : ℝ) * D H θ κ lam + D H θ κ lam) ∧
      (∑ j, u j + (s : ℝ) * D H θ κ lam + A θ κ lam) /
      (∑ j, u j + (s : ℝ) * D H θ κ lam + D H θ κ lam) ≤ 1 := fun s _ => by
    have : (0 : ℝ) ≤ s * D H θ κ lam := mul_nonneg (Nat.cast_nonneg s) hD
    have hden : 0 < ∑ j, u j + (s : ℝ) * D H θ κ lam + D H θ κ lam := by linarith
    exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by linarith)⟩
  unfold P
  exact ⟨Finset.prod_nonneg fun s hs => (hf s hs).1,
    Finset.prod_le_one₀ (fun s hs => (hf s hs).1) (fun s hs => (hf s hs).2)⟩

theorem W_formula {u : H → ℝ} (hN : 0 < ∑ j, u j) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (t : ℕ) :
    W θ κ lam β u t
      = β ^ t * Seq H θ κ lam - c θ κ lam * gapsq u * (β ^ t * P θ κ lam u t ^ 2) := by
  obtain ⟨hA, hAD⟩ := AD_facts (H := H) hθ hκ hl0 hl1
  unfold W c
  rw [msurplus_iterate hN hκ (le_trans hA hAD)]
  ring

theorem W_bounds {u : H → ℝ} (hN : 0 < ∑ j, u j) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hβ : 0 ≤ β) (t : ℕ) :
    β ^ t * (Seq H θ κ lam - c θ κ lam * gapsq u) ≤ W θ κ lam β u t ∧
      W θ κ lam β u t ≤ β ^ t * Seq H θ κ lam := by
  obtain ⟨hA, hAD⟩ := AD_facts (H := H) hθ hκ hl0 hl1
  obtain ⟨hP0, hP1⟩ := P_bounds hN hA hAD t
  have hb : 0 ≤ β ^ t := pow_nonneg hβ t
  have hc : 0 ≤ c θ κ lam := by unfold c; exact div_nonneg (by positivity) (by linarith)
  have hg : 0 ≤ gapsq u := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hP2 : P θ κ lam u t ^ 2 ≤ 1 := by nlinarith
  have hcg : 0 ≤ c θ κ lam * gapsq u := mul_nonneg hc hg
  rw [W_formula hN hθ hκ hl0 hl1]
  constructor
  · have h1 : c θ κ lam * gapsq u * (β ^ t * P θ κ lam u t ^ 2)
        ≤ c θ κ lam * gapsq u * β ^ t :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hb hP2) hcg
    have e : β ^ t * (Seq H θ κ lam - c θ κ lam * gapsq u)
        = β ^ t * Seq H θ κ lam - c θ κ lam * gapsq u * β ^ t := by ring
    rw [e]; linarith
  · have : 0 ≤ c θ κ lam * gapsq u * (β ^ t * P θ κ lam u t ^ 2) :=
      mul_nonneg hcg (mul_nonneg hb (sq_nonneg _))
    linarith

theorem W_summable {u : H → ℝ} (hN : 0 < ∑ j, u j) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Summable (W θ κ lam β u) := by
  have hc : 0 ≤ c θ κ lam := by unfold c; exact div_nonneg (by positivity) (by linarith)
  have hg : 0 ≤ gapsq u := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcg : 0 ≤ c θ κ lam * gapsq u := mul_nonneg hc hg
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right (|Seq H θ κ lam| + c θ κ lam * gapsq u))
    (fun t => ?_)
  show ‖W θ κ lam β u t‖ ≤ β ^ t * (|Seq H θ κ lam| + c θ κ lam * gapsq u)
  obtain ⟨h1, h2⟩ := W_bounds (u := u) hN hθ hκ hl0 hl1 hβ0 t
  have hb : 0 ≤ β ^ t := pow_nonneg hβ0 t
  have hS := mul_le_mul_of_nonneg_left (le_abs_self (Seq H θ κ lam)) hb
  have hS' := mul_le_mul_of_nonneg_left (neg_abs_le (Seq H θ κ lam)) hb
  have hbc := mul_nonneg hb hcg
  have e1 : β ^ t * (|Seq H θ κ lam| + c θ κ lam * gapsq u)
      = β ^ t * |Seq H θ κ lam| + β ^ t * (c θ κ lam * gapsq u) := by ring
  have e2 : β ^ t * (Seq H θ κ lam - c θ κ lam * gapsq u)
      = β ^ t * Seq H θ κ lam - β ^ t * (c θ κ lam * gapsq u) := by ring
  rw [mul_neg] at hS'
  rw [e2] at h1
  rw [Real.norm_eq_abs, abs_le, e1]
  constructor <;> linarith

theorem geo_sum (hβ0 : 0 ≤ β) (hβ1 : β < 1) (K : ℝ) :
    ∑' t : ℕ, β ^ t * K = K / (1 - β) := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1, div_eq_inv_mul]

theorem value_bounds {u : H → ℝ} (hN : 0 < ∑ j, u j) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (Seq H θ κ lam - c θ κ lam * gapsq u) / (1 - β) ≤ ∑' t, W θ κ lam β u t ∧
      ∑' t, W θ κ lam β u t ≤ Seq H θ κ lam / (1 - β) := by
  have hg := summable_geometric_of_lt_one hβ0 hβ1
  have hW := W_summable (u := u) hN hθ hκ hl0 hl1 hβ0 hβ1
  constructor
  · rw [← geo_sum hβ0 hβ1]
    exact (hg.mul_right _).tsum_le_tsum
      (fun t => (W_bounds (u := u) hN hθ hκ hl0 hl1 hβ0 t).1) hW
  · rw [← geo_sum hβ0 hβ1]
    exact hW.tsum_le_tsum (fun t => (W_bounds (u := u) hN hθ hκ hl0 hl1 hβ0 t).2)
      (hg.mul_right _)

theorem value_pro_rata {u : H → ℝ} (hN : 0 < ∑ j, u j) (hθ : 0 < θ) (hκ : 0 < κ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∑' t, W θ κ 1 β u t = Seq H θ κ 1 / (1 - β) := by
  have e : ∀ t, W θ κ 1 β u t = β ^ t * Seq H θ κ 1 := fun t => by
    rw [W_formula hN hθ hκ zero_le_one le_rfl]; unfold c; ring
  simp only [e]
  exact geo_sum hβ0 hβ1 _

omit [Nonempty H] in
theorem Seq_le_one (hκ : 0 < κ) : Seq H θ κ lam ≤ Seq H θ κ 1 := by
  have hm1 : m H 1 = 1 := by unfold m; simp
  have hn : (0 : ℝ) ≤ Fintype.card H := Nat.cast_nonneg _
  unfold MixedWelfarePath.Seq; rw [hm1]
  have h : m H lam - m H lam ^ 2 / 2 ≤ 1 - 1 ^ 2 / 2 := by nlinarith [sq_nonneg (m H lam - 1)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hn) (div_nonneg (sq_nonneg θ) hκ.le)

theorem pro_rata_best {u : H → ℝ} (hN : 0 < ∑ j, u j) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∑' t, W θ κ lam β u t ≤ ∑' t, W θ κ 1 β u t := by
  rw [value_pro_rata hN hθ hκ hβ0 hβ1]
  exact le_trans (value_bounds hN hθ hκ hl0 hl1 hβ0 hβ1).2
    (div_le_div_of_nonneg_right (Seq_le_one hκ) (by linarith))

end DiscountedMixedWelfare

end

#print axioms DiscountedMixedWelfare.AD_facts
#print axioms DiscountedMixedWelfare.P_bounds
#print axioms DiscountedMixedWelfare.W_formula
#print axioms DiscountedMixedWelfare.W_bounds
#print axioms DiscountedMixedWelfare.W_summable
#print axioms DiscountedMixedWelfare.geo_sum
#print axioms DiscountedMixedWelfare.value_bounds
#print axioms DiscountedMixedWelfare.value_pro_rata
#print axioms DiscountedMixedWelfare.Seq_le_one
#print axioms DiscountedMixedWelfare.pro_rata_best
