import IncomeMultiplier
import FixedPointTheorems.brouwer

/-! Stage 737: the Negishi weight fixed point for reserve income (D1, 728's open item).

728 showed that with a state-independent income term `y > 0` a household facing income-adjusted reservation prices
spends only the share `phi < 1` of its savings, so the planner weight `S` must be replaced by a weight `w` with
`w · phi = S`. Here:

(i)   `negishi_budget`: if the first-order conditions hold at weight `w` (reservation price `resvY … w …` equals the
      price wherever the holding is positive) and `w · phi = S`, then the household's budget holds exactly:
      `Σ_j q_j u_j = S`. So the budget gap is the only missing equilibrium condition.
(ii)  `weight_selfmap`: if `phimin ≤ Φ ≤ 1`, `0 < phimin`, `0 < S`, the update `w ↦ S/Φ` maps into
      `[S, S/phimin]`, a compact box. So the weight map is a self-map of a compact convex set.
(iii) `weight_exists`: for ONE household (or a representative household), if the spending share `Φ(w)` at the
      planner allocation is continuous in the weight on `[S, S/phimin]`, a weight with `w · Φ(w) = S` exists
      (intermediate value theorem). With (i), this closes A3 for one household.

(iv)  `weights_exist`: ANY finite number of households: if each spending share `Φ_h(w)` is continuous in the weight
      profile on the box `Π_h [S_h, S_h/phimin]` and lies in `[phimin, 1]`, a weight profile with
      `w_h · Φ_h(w) = S_h` for every `h` exists. Proof: `w ↦ (S_h/Φ_h(w))_h` is a continuous self-map of the box
      (ii), and the box is compact, convex and nonempty, so Brouwer's fixed-point theorem applies
      (`FixedPointTheorems.brouwer`, harfe/fixed-point-theorems-lean4, MIT, already a dependency of this repo).

Not claimed in Lean: continuity of `Φ_h` in the weight profile (maximum theorem plus uniqueness of the planner's
wealth profile, on paper; 729's `cont_of_unique` route applies). It is a hypothesis of (iv).
Status: compiled in the library build (see the stage note for the label). -/
noncomputable section
open scoped BigOperators
open Set

namespace NegishiIncome
open OverlapUniqueness IncomeMultiplier

variable {Sx J : Type*} [Fintype Sx] [Fintype J]

/-- (i) First-order conditions plus the weight equation give the budget. -/
theorem negishi_budget {π : Sx → ℝ} {R : Sx → J → ℝ} {w y S : ℝ} {u q : J → ℝ}
    (hfoc : ∀ j, 0 < u j → resvY π R w y u j = q j) (hu : ∀ j, 0 ≤ u j)
    (hw : w * phi π R y u = S) : ∑ j, q j * u j = S := by
  rw [← hw, ← spend_resvY]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases (hu j).lt_or_eq with h | h
  · rw [hfoc j h, mul_comm]
  · rw [← h]; ring

/-- (ii) The weight update maps into a compact interval. -/
theorem weight_selfmap {S Φ phimin : ℝ} (hS : 0 < S) (hm : 0 < phimin) (hlo : phimin ≤ Φ) (hhi : Φ ≤ 1) :
    S / Φ ∈ Icc S (S / phimin) := by
  have hΦ : 0 < Φ := hm.trans_le hlo
  refine ⟨?_, div_le_div_of_nonneg_left hS.le hm hlo⟩
  rw [le_div_iff₀ hΦ]; nlinarith

/-- (iii) One household: a Negishi weight exists. -/
theorem weight_exists {S phimin : ℝ} {Φ : ℝ → ℝ} (hS : 0 < S) (hm : 0 < phimin) (hm1 : phimin ≤ 1)
    (hc : ContinuousOn Φ (Icc S (S / phimin)))
    (hlo : ∀ w ∈ Icc S (S / phimin), phimin ≤ Φ w) (hhi : ∀ w ∈ Icc S (S / phimin), Φ w ≤ 1) :
    ∃ w ∈ Icc S (S / phimin), w * Φ w = S := by
  have hab : S ≤ S / phimin := by rw [le_div_iff₀ hm]; nlinarith
  have hG : ContinuousOn (fun w => w * Φ w - S) (Icc S (S / phimin)) :=
    (continuousOn_id.mul hc).sub continuousOn_const
  have ha : S * Φ S - S ≤ 0 := by nlinarith [hhi S ⟨le_rfl, hab⟩]
  have hb : 0 ≤ S / phimin * Φ (S / phimin) - S := by
    have h1 := hlo (S / phimin) ⟨hab, le_rfl⟩
    have h2 : S / phimin * phimin = S := div_mul_cancel₀ S hm.ne'
    have h3 := mul_le_mul_of_nonneg_left h1 (div_nonneg hS.le hm.le)
    linarith
  obtain ⟨w, hw, hGw⟩ := intermediate_value_Icc hab hG ⟨ha, hb⟩
  exact ⟨w, hw, by simp only at hGw; linarith⟩

/-- The weight box. -/
def box {Hh : Type*} (S : Hh → ℝ) (phimin : ℝ) : Set (Hh → ℝ) :=
  Set.pi Set.univ fun h => Icc (S h) (S h / phimin)

/-- (iv) Several households: Negishi weights exist (Brouwer). -/
theorem weights_exist {Hh : Type*} [Fintype Hh] {S : Hh → ℝ} {phimin : ℝ} {Φ : Hh → (Hh → ℝ) → ℝ}
    (hS : ∀ h, 0 < S h) (hm : 0 < phimin) (hm1 : phimin ≤ 1)
    (hc : ∀ h, ContinuousOn (Φ h) (box S phimin))
    (hlo : ∀ h, ∀ w ∈ box S phimin, phimin ≤ Φ h w) (hhi : ∀ h, ∀ w ∈ box S phimin, Φ h w ≤ 1) :
    ∃ w ∈ box S phimin, ∀ h, w h * Φ h w = S h := by
  set B := box S phimin with hB
  have hcvx : Convex ℝ B := convex_pi fun h _ => convex_Icc _ _
  have hcpt : IsCompact B := isCompact_univ_pi fun h => isCompact_Icc
  have hne : B.Nonempty :=
    ⟨S, fun h _ => ⟨le_rfl, by rw [le_div_iff₀ hm]; nlinarith [hS h]⟩⟩
  let T : (Hh → ℝ) → (Hh → ℝ) := fun w h => S h / Φ h w
  have hT : ∀ w ∈ B, T w ∈ B := fun w hw h _ =>
    weight_selfmap (hS h) hm (hlo h w hw) (hhi h w hw)
  have hTc : ContinuousOn T B := continuousOn_pi.2 fun h =>
    continuousOn_const.div (hc h) fun w hw => (hm.trans_le (hlo h w hw)).ne'
  let f : C(B, B) := ⟨fun x => ⟨T x, hT x x.2⟩,
    (hTc.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _⟩
  obtain ⟨x, hx⟩ := brouwer_fixed_point B hcvx hcpt hne f
  refine ⟨x, x.2, fun h => ?_⟩
  have h1 : S h / Φ h x.1 = x.1 h := congrFun (congrArg Subtype.val hx) h
  have hΦ : 0 < Φ h x.1 := hm.trans_le (hlo h x.1 x.2)
  rw [← h1, div_mul_cancel₀ _ hΦ.ne']

end NegishiIncome

end

#print axioms NegishiIncome.negishi_budget
#print axioms NegishiIncome.weight_exists
#print axioms NegishiIncome.weights_exist
