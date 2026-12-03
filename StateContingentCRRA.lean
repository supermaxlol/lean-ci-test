import StateContingentIssues
import CESComplementsUnique

/-! Stage 477 (draft): non-log (CRRA) utility in the state-contingent multi-issue equilibrium.

Stage 453: issue `j` pays `x_j > 0` per unit in outcome state `j` only (probability
`π_j > 0`); log households spend `π_j S` on issue `j` whatever payoffs and prices, so payoffs
do not affect the equilibrium. Open was non-log utility.

Households have CRRA utility `c^(1−γ)/(1−γ)` with `γ > 0`, `γ ≠ 1`. Write `p = 1 − γ`,
`z_j = x_j/q_j` (payoff per unit of money spent on issue `j`).

(i) `tangent`: `c^p/p ≤ d^p/p + d^(p−1)(c − d)` for `c, d > 0`, `p ≤ 1`, `p ≠ 0` (the
    utility lies below its tangent line; Bernoulli for `p > 0`, `exp`/`log` bounds for `p < 0`).
(ii) `crra_optimal`: spending `y*_j = S w_j / Σw` with `w_j = (π_j z_j^p)^(1/γ)` maximises
     `Σ π_j (z_j y_j)^p / p` over all positive `y` with `Σ y = S`.
(iii) `crra_units_eq`: the units this buys, `y*_j / q_j`, are exactly the CES demand of
      stage 429 with elasticity `σ = 1/γ`, wealth `S` and weights
      `a_j = π_j^(1/γ) x_j^((1−γ)/γ)`.
(iv) `crra_exists_unique`: so the joint equilibrium of all issues exists (446) and is unique
     (471, with 429), for every `γ > 0`.
(v) `weights_log`: at `γ = 1` the weights are `π`, recovering stage 453. For `γ ≠ 1` payoffs
    enter the weights, so they change spending and prices, not only welfare.

Not proved: payoffs overlapping across states (general incomplete markets); heterogeneous
`γ` across households. -/
noncomputable section
open scoped BigOperators
open Real

namespace StateContingentCRRA
open JointProduction MultiIssueEquilibrium CrossPriceUniqueness

theorem key_ineq {p r : ℝ} (hp1 : p ≤ 1) (hp0 : p ≠ 0) (hr : 0 < r) :
    (r ^ p - 1) / p ≤ r - 1 := by
  rcases lt_or_gt_of_ne hp0 with hn | hpos
  · rw [div_le_iff_of_neg hn]
    have h1 : 1 + p * log r ≤ r ^ p := by
      rw [rpow_def_of_pos hr]
      have := add_one_le_exp (log r * p)
      linarith [mul_comm p (log r)]
    have h2 : p * (r - 1) ≤ p * log r :=
      mul_le_mul_of_nonpos_left (log_le_sub_one_of_pos hr) hn.le
    nlinarith
  · rw [div_le_iff₀ hpos]
    have := rpow_one_add_le_one_add_mul_self (s := r - 1) (by linarith) hpos.le hp1
    rw [show 1 + (r - 1) = r by ring] at this
    linarith

theorem tangent {p c d : ℝ} (hp1 : p ≤ 1) (hp0 : p ≠ 0) (hc : 0 < c) (hd : 0 < d) :
    c ^ p / p ≤ d ^ p / p + d ^ (p - 1) * (c - d) := by
  have hk := key_ineq hp1 hp0 (div_pos hc hd)
  have hcd : c = d * (c / d) := by field_simp
  have e1 : c ^ p = d ^ p * (c / d) ^ p := by
    conv_lhs => rw [hcd]
    rw [mul_rpow hd.le (div_pos hc hd).le]
  have e2 : d ^ (p - 1) = d ^ p / d := rpow_sub_one hd.ne' p
  have hdp : 0 < d ^ p := rpow_pos_of_pos hd p
  rw [e1, e2]
  have : d ^ p * (c / d) ^ p / p - d ^ p / p = d ^ p * (((c / d) ^ p - 1) / p) := by ring
  have h3 : d ^ p * (((c / d) ^ p - 1) / p) ≤ d ^ p * (c / d - 1) :=
    mul_le_mul_of_nonneg_left hk hdp.le
  have h4 : d ^ p * (c / d - 1) = d ^ p / d * (c - d) := by field_simp
  linarith

variable {J : Type*} [Fintype J]

/-- Unnormalised optimal spending weights. -/
def w (γ : ℝ) (pb z : J → ℝ) (j : J) : ℝ := (pb j * z j ^ (1 - γ)) ^ (1 / γ)

/-- Optimal spending. -/
def ystar (γ S : ℝ) (pb z : J → ℝ) (j : J) : ℝ := S * w γ pb z j / ∑ k, w γ pb z k

omit [Fintype J] in
theorem w_pos {γ : ℝ} {pb z : J → ℝ} (hpb : ∀ j, 0 < pb j) (hz : ∀ j, 0 < z j) (j : J) :
    0 < w γ pb z j :=
  rpow_pos_of_pos (mul_pos (hpb j) (rpow_pos_of_pos (hz j) _)) _

theorem foc [Nonempty J] {γ S : ℝ} {pb z : J → ℝ} (hγ : 0 < γ) (hpb : ∀ j, 0 < pb j) (hz : ∀ j, 0 < z j)
    (hS : 0 < S) (j : J) :
    pb j * ((z j * ystar γ S pb z j) ^ (1 - γ - 1) * z j)
      = (S / ∑ k, w γ pb z k) ^ (-γ) := by
  have hW : 0 < ∑ k, w γ pb z k := Finset.sum_pos (fun k _ => w_pos hpb hz k) Finset.univ_nonempty
  set c0 := S / ∑ k, w γ pb z k with hc0
  have hc00 : 0 < c0 := div_pos hS hW
  have hy : ystar γ S pb z j = c0 * w γ pb z j := by unfold ystar; rw [hc0]; ring
  have hzj := hz j
  have hpz : 0 < pb j * z j ^ (1 - γ) := mul_pos (hpb j) (rpow_pos_of_pos hzj _)
  rw [hy, show (1 - γ - 1) = -γ by ring, mul_rpow hzj.le (mul_pos hc00 (w_pos hpb hz j)).le,
    mul_rpow hc00.le (w_pos hpb hz j).le]
  have hw : w γ pb z j ^ (-γ) = (pb j * z j ^ (1 - γ))⁻¹ := by
    unfold w
    rw [← rpow_mul hpz.le, show 1 / γ * -γ = -1 by field_simp, rpow_neg_one]
  have hz1 : z j ^ (-γ) * z j = z j ^ (1 - γ) := by
    rw [show (1 - γ) = -γ + 1 by ring, rpow_add hzj, rpow_one]
  rw [hw]
  have hzp : 0 < z j ^ (1 - γ) := rpow_pos_of_pos hzj _
  calc pb j * (z j ^ (-γ) * (c0 ^ (-γ) * (pb j * z j ^ (1 - γ))⁻¹) * z j)
      = pb j * (z j ^ (-γ) * z j) * c0 ^ (-γ) * (pb j * z j ^ (1 - γ))⁻¹ := by ring
    _ = c0 ^ (-γ) := by
        rw [hz1]; field_simp [(hpb j).ne', hzp.ne']

theorem ystar_sum [Nonempty J] {γ S : ℝ} {pb z : J → ℝ} (hpb : ∀ j, 0 < pb j) (hz : ∀ j, 0 < z j) :
    ∑ j, ystar γ S pb z j = S := by
  have hW : 0 < ∑ k, w γ pb z k := Finset.sum_pos (fun k _ => w_pos hpb hz k) Finset.univ_nonempty
  unfold ystar
  rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc, div_self hW.ne', mul_one]

theorem ystar_pos [Nonempty J] {γ S : ℝ} {pb z : J → ℝ} (hpb : ∀ j, 0 < pb j) (hz : ∀ j, 0 < z j)
    (hS : 0 < S) (j : J) : 0 < ystar γ S pb z j := by
  have hW : 0 < ∑ k, w γ pb z k := Finset.sum_pos (fun k _ => w_pos hpb hz k) Finset.univ_nonempty
  unfold ystar; exact div_pos (mul_pos hS (w_pos hpb hz j)) hW

/-- (ii) Optimal CRRA portfolio over outcome-contingent issues. -/
theorem crra_optimal [Nonempty J] {γ S : ℝ} {pb z y : J → ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1)
    (hpb : ∀ j, 0 < pb j) (hz : ∀ j, 0 < z j) (hS : 0 < S) (hy : ∀ j, 0 < y j)
    (hyS : ∑ j, y j = S) :
    ∑ j, pb j * ((z j * y j) ^ (1 - γ) / (1 - γ))
      ≤ ∑ j, pb j * ((z j * ystar γ S pb z j) ^ (1 - γ) / (1 - γ)) := by
  have hp1 : 1 - γ ≤ 1 := by linarith
  have hp0 : 1 - γ ≠ 0 := fun h => hγ1 (by linarith)
  set μ := (S / ∑ k, w γ pb z k) ^ (-γ) with hμ
  have hj : ∀ j, pb j * ((z j * y j) ^ (1 - γ) / (1 - γ))
      ≤ pb j * ((z j * ystar γ S pb z j) ^ (1 - γ) / (1 - γ)) + μ * (y j - ystar γ S pb z j) := by
    intro j
    have ht := tangent hp1 hp0 (mul_pos (hz j) (hy j)) (mul_pos (hz j) (ystar_pos (γ := γ) hpb hz hS j))
    have hf := foc hγ hpb hz hS j
    have := mul_le_mul_of_nonneg_left ht (hpb j).le
    have e : pb j * ((z j * ystar γ S pb z j) ^ (1 - γ - 1)
        * (z j * y j - z j * ystar γ S pb z j))
        = pb j * ((z j * ystar γ S pb z j) ^ (1 - γ - 1) * z j) * (y j - ystar γ S pb z j) := by
      ring
    rw [← hμ] at hf
    rw [hf] at e
    rw [mul_add, e] at this
    exact this
  have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hyS, ystar_sum (γ := γ) hpb hz,
    sub_self, mul_zero, add_zero] at hs
  exact hs

/-- CES weights induced by CRRA preferences. -/
def weights (γ : ℝ) (pb x : J → ℝ) (j : J) : ℝ := pb j ^ (1 / γ) * x j ^ ((1 - γ) * (1 / γ))

omit [Fintype J] in
theorem weights_pos {γ : ℝ} {pb x : J → ℝ} (hpb : ∀ j, 0 < pb j) (hx : ∀ j, 0 < x j) (j : J) :
    0 < weights γ pb x j :=
  mul_pos (rpow_pos_of_pos (hpb j) _) (rpow_pos_of_pos (hx j) _)

omit [Fintype J] in
theorem weights_log (pb x : J → ℝ) : weights 1 pb x = pb := by
  funext j; simp [weights]

omit [Fintype J] in
theorem w_eq {γ : ℝ} (hγ : 0 < γ) {pb x q : J → ℝ} (hpb : ∀ j, 0 < pb j) (hx : ∀ j, 0 < x j)
    (hq : ∀ j, 0 < q j) (j : J) :
    w γ pb (fun k => x k / q k) j = weights γ pb x j * q j ^ (1 - 1 / γ) := by
  unfold w weights
  have hxq : 0 < x j / q j := div_pos (hx j) (hq j)
  rw [mul_rpow (hpb j).le (rpow_pos_of_pos hxq _).le, ← rpow_mul hxq.le,
    div_rpow (hx j).le (hq j).le]
  have he : (1 - 1 / γ) = -((1 - γ) * (1 / γ)) := by field_simp; ring
  rw [he, rpow_neg (hq j).le]
  ring

/-- (iii) The units bought by the optimal portfolio are CES demand with `σ = 1/γ`. -/
theorem crra_units_eq [Nonempty J] {γ S : ℝ} (hγ : 0 < γ) {pb x q : J → ℝ} (hpb : ∀ j, 0 < pb j)
    (hx : ∀ j, 0 < x j) (hq : ∀ j, 0 < q j) (j : J) :
    ystar γ S pb (fun k => x k / q k) j / q j = cesDemand S (1 / γ) (weights γ pb x) q j := by
  unfold ystar cesDemand cesDen
  rw [Finset.sum_congr rfl fun k _ => w_eq hγ hpb hx hq k, w_eq hγ hpb hx hq j]
  have hqj := hq j
  have e : q j ^ (-(1 / γ)) = q j ^ (1 - 1 / γ) / q j := by
    rw [← rpow_sub_one hqj.ne']; congr 1; ring
  rw [e]
  have hD : 0 < ∑ k, weights γ pb x k * q k ^ (1 - 1 / γ) :=
    Finset.sum_pos (fun k _ => mul_pos (weights_pos hpb hx k) (rpow_pos_of_pos (hq k) _))
      Finset.univ_nonempty
  field_simp

/-- (iv) Existence and uniqueness of the joint equilibrium under CRRA, every `γ > 0`. -/
theorem crra_exists_unique [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {γ S : ℝ} (hγ : 0 < γ) (hS : 0 < S) {pb x : J → ℝ} (hpb : ∀ j, 0 < pb j)
    (hx : ∀ j, 0 < x j) :
    ∃ q, MultiJoint θ K (cesDemand S (1 / γ) (weights γ pb x)) q ∧
      ∀ q', MultiJoint θ K (cesDemand S (1 / γ) (weights γ pb x)) q' → q' = q := by
  obtain ⟨q, hq⟩ := CESComplements.ces_exists_all θ K hθ hK hS (σ := 1 / γ) (by positivity)
    (weights_pos (γ := γ) hpb hx)
  exact ⟨q, hq, fun q' hq' =>
    CESComplementsUnique.ces_unique_pos θ K hθ hK hS.le (σ := 1 / γ) (by positivity)
      (weights_pos (γ := γ) hpb hx)
      hq' hq⟩

end StateContingentCRRA

end

#print axioms StateContingentCRRA.key_ineq
#print axioms StateContingentCRRA.tangent
#print axioms StateContingentCRRA.foc
#print axioms StateContingentCRRA.crra_optimal
#print axioms StateContingentCRRA.weights_log
#print axioms StateContingentCRRA.w_eq
#print axioms StateContingentCRRA.crra_units_eq
#print axioms StateContingentCRRA.crra_exists_unique
