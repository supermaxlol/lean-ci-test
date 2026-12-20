import LogUniqueness

/-! Stage 425: uniqueness of the stage-414 multi-issue equilibrium beyond log households.

Stage 421 proved uniqueness when demand for issue `j` is `A j / q j` (log households: constant
spending). Here demand for each issue may be any function of that issue's own price
(`D q j = f j (q j)`, "separable"). Proved:

(i) `separable_unique_strict`: if each `f j` is strictly decreasing on `(0, ∞)`, the
    equilibrium is unique. Supply `min (θ q) K` is nondecreasing, so a strictly decreasing
    demand crosses it at most once;
(ii) `separable_unique_spending`: if spending `q · f j q` is nonincreasing on `(0, ∞)`
     (elastic or unit-elastic demand), the equilibrium is unique. Issue proceeds are strictly
     increasing (stage 421). This contains stage 421 as the constant-spending case;
(iii) CRRA saving demand. A household with wealth `w`, patience `β` and CRRA utility
      (`γ > 0`) splits `w` between consumption now and units of an issue paying 1 later at
      price `q`. The closed form `crraSave w β γ q = w / (q + (q/β)^(1/γ))` satisfies the
      budget (`crra_budget`) and the first-order condition `c^(−γ) q = β s^(−γ)`
      (`crra_foc`). It is strictly decreasing in `q` for EVERY `γ > 0`
      (`crraSave_strictAnti`), so (`crra_unique`) the equilibrium with any finite number of
      CRRA households per issue, each with its own `w, β, γ`, is unique;
(iv) `flat_demand_two_equilibria`: the condition cannot simply be dropped. With demand fixed
     at capacity (neither strictly decreasing nor with nonincreasing spending) prices 1 and 2
     are both equilibria.

Limits. Separability is a real restriction: each household's budget for issue `j` is fixed
and does not respond to the prices of other issues (segmented budgets). Uniqueness with
cross-price substitution between issues is NOT proved. For (iii) the first-order condition
and the budget are proved; that the closed form is the household's optimum (by strict
concavity) is the standard argument and is not re-proved in this file. -/
noncomputable section
open scoped BigOperators
open Set

namespace BeyondLogUniqueness
open JointProduction MultiIssueEquilibrium LogUniqueness

/-- Demand for issue `j` depends only on its own price. -/
def sepDemand {J : Type*} (f : J → ℝ → ℝ) (q : J → ℝ) (j : J) : ℝ := f j (q j)

theorem supply_mono {θ K q₁ q₂ : ℝ} (hθ : 0 < θ) (h : q₁ ≤ q₂) :
    supplyAt θ K q₁ ≤ supplyAt θ K q₂ :=
  min_le_min (by nlinarith) le_rfl

/-- (i) Strictly decreasing separable demand: unique equilibrium. -/
theorem separable_unique_strict {J : Type*} [Fintype J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j)
    (f : J → ℝ → ℝ) (hf : ∀ j, StrictAntiOn (f j) (Ioi 0)) {q q' : J → ℝ}
    (h : MultiJoint θ K (sepDemand f) q) (h' : MultiJoint θ K (sepDemand f) q') : q = q' := by
  funext j
  have c1 : f j (q j) = supplyAt (θ j) (K j) (q j) := h.clears j
  have c2 : f j (q' j) = supplyAt (θ j) (K j) (q' j) := h'.clears j
  have p1 := h.price_pos j
  have p2 := h'.price_pos j
  rcases lt_trichotomy (q j) (q' j) with hlt | heq | hgt
  · have := hf j p1 p2 hlt
    have := supply_mono (K := K j) (hθ j) hlt.le
    linarith
  · exact heq
  · have := hf j p2 p1 hgt
    have := supply_mono (K := K j) (hθ j) hgt.le
    linarith

/-- (ii) Nonincreasing spending: unique equilibrium. -/
theorem separable_unique_spending {J : Type*} [Fintype J] (θ K : J → ℝ)
    (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j) (f : J → ℝ → ℝ)
    (hf : ∀ j, AntitoneOn (fun x => x * f j x) (Ioi 0)) {q q' : J → ℝ}
    (h : MultiJoint θ K (sepDemand f) q) (h' : MultiJoint θ K (sepDemand f) q') : q = q' := by
  funext j
  have c1 : f j (q j) = supplyAt (θ j) (K j) (q j) := h.clears j
  have c2 : f j (q' j) = supplyAt (θ j) (K j) (q' j) := h'.clears j
  have p1 := h.price_pos j
  have p2 := h'.price_pos j
  rcases lt_trichotomy (q j) (q' j) with hlt | heq | hgt
  · have r := revenue_strictMono (hθ j) (hK j) p1 hlt
    have a : q' j * f j (q' j) ≤ q j * f j (q j) := hf j p1 p2 hlt.le
    rw [c1, c2] at a
    linarith
  · exact heq
  · have r := revenue_strictMono (hθ j) (hK j) p2 hgt
    have a : q j * f j (q j) ≤ q' j * f j (q' j) := hf j p2 p1 hgt.le
    rw [c1, c2] at a
    linarith

/-- Stage 421 is the constant-spending case of (ii). -/
theorem log_is_special {J : Type*} (A : J → ℝ) :
    logDemand A = sepDemand (fun j x => A j / x) := rfl

theorem log_spending_antitone {J : Type*} (A : J → ℝ) (j : J) :
    AntitoneOn (fun x => x * (A j / x)) (Ioi 0) := by
  intro x hx y hy _
  simp only
  rw [mul_div_cancel₀ _ (show (0:ℝ) < x from hx).ne', mul_div_cancel₀ _ (show (0:ℝ) < y from hy).ne']

/-! ### CRRA saving demand -/

/-- Units of the issue bought by a CRRA household (wealth `w`, patience `β`, curvature `γ`). -/
def crraSave (w β γ q : ℝ) : ℝ := w / (q + (q / β) ^ (1 / γ))

theorem den_pos {β γ q : ℝ} (hβ : 0 < β) (hq : 0 < q) : 0 < q + (q / β) ^ (1 / γ) :=
  add_pos_of_pos_of_nonneg hq (Real.rpow_nonneg (div_pos hq hβ).le _)

/-- Budget: consumption now `c = s (q/β)^(1/γ)` plus spending `q s` equals wealth. -/
theorem crra_budget {w β γ q : ℝ} (hβ : 0 < β) (hq : 0 < q) :
    crraSave w β γ q * (q / β) ^ (1 / γ) + q * crraSave w β γ q = w := by
  unfold crraSave
  have := den_pos (γ := γ) hβ hq
  field_simp
  ring

/-- First-order condition `c^(−γ) q = β s^(−γ)` with `c = s (q/β)^(1/γ)`. -/
theorem crra_foc {s β γ q : ℝ} (hs : 0 < s) (hβ : 0 < β) (hγ : 0 < γ) (hq : 0 < q) :
    (s * (q / β) ^ (1 / γ)) ^ (-γ) * q = β * s ^ (-γ) := by
  have hqb : 0 < q / β := div_pos hq hβ
  rw [Real.mul_rpow hs.le (Real.rpow_nonneg hqb.le _), ← Real.rpow_mul hqb.le,
    show 1 / γ * -γ = -1 by field_simp, Real.rpow_neg_one]
  field_simp

theorem crraSave_pos {w β γ q : ℝ} (hw : 0 < w) (hβ : 0 < β) (hq : 0 < q) :
    0 < crraSave w β γ q :=
  div_pos hw (den_pos hβ hq)

/-- (iii) CRRA saving demand is strictly decreasing in the price, for every `γ > 0`. -/
theorem crraSave_strictAnti {w β γ : ℝ} (hw : 0 < w) (hβ : 0 < β) (hγ : 0 < γ) :
    StrictAntiOn (crraSave w β γ) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  unfold crraSave
  apply div_lt_div_of_pos_left hw (den_pos hβ hx')
  have : (x / β) ^ (1 / γ) ≤ (y / β) ^ (1 / γ) :=
    Real.rpow_le_rpow (div_pos hx' hβ).le (div_le_div_of_nonneg_right hxy.le hβ.le)
      (by positivity)
  linarith

/-- (iii) Several CRRA households per issue: unique equilibrium. -/
theorem crra_unique {J I : Type*} [Fintype J] [Fintype I] [Nonempty I] (θ K : J → ℝ)
    (hθ : ∀ j, 0 < θ j) (w β γ : I → J → ℝ) (hw : ∀ i j, 0 < w i j) (hβ : ∀ i j, 0 < β i j)
    (hγ : ∀ i j, 0 < γ i j) {q q' : J → ℝ}
    (h : MultiJoint θ K (sepDemand fun j x => ∑ i, crraSave (w i j) (β i j) (γ i j) x) q)
    (h' : MultiJoint θ K (sepDemand fun j x => ∑ i, crraSave (w i j) (β i j) (γ i j) x) q') :
    q = q' := by
  refine separable_unique_strict θ K hθ _ (fun j x hx y hy hxy => ?_) h h'
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
    crraSave_strictAnti (hw i j) (hβ i j) (hγ i j) hx hy hxy

/-! ### (iv) Without the condition: two equilibria -/

theorem flat_demand_two_equilibria :
    MultiJoint (fun _ : Unit => (1 : ℝ)) (fun _ => 1) (fun _ _ => 1) (fun _ => 1) ∧
      MultiJoint (fun _ : Unit => (1 : ℝ)) (fun _ => 1) (fun _ _ => 1) (fun _ => 2) := by
  constructor <;>
  · refine ⟨fun _ => by norm_num, fun _ => supply_optimal (by norm_num) (by norm_num)
      (by norm_num), fun _ => ?_, fun _ => funded (by norm_num) (by norm_num) (by norm_num)⟩
    norm_num [supplyAt]


/-- Witness (Stage 425): `separable_unique_strict` on the one-issue model
`θ = K = 1`, demand `1 / x`, equilibrium price `1`: every equilibrium price
equals `1`. -/
theorem stage425_witness_separable_unique :
    ∀ q' : Unit → ℝ,
      MultiJoint (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ))
        (sepDemand (fun (_ : Unit) (x : ℝ) => (1 : ℝ) / x)) q' →
      q' = fun _ : Unit => (1 : ℝ) := by
  intro q' hq'
  have hq : MultiJoint (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ))
      (sepDemand (fun (_ : Unit) (x : ℝ) => (1 : ℝ) / x))
      (fun _ : Unit => (1 : ℝ)) := by
    refine ⟨fun _ : Unit => by norm_num,
      fun _ : Unit => supply_optimal (by norm_num) (by norm_num) (by norm_num),
      fun _ : Unit => ?_,
      fun _ : Unit => funded (by norm_num) (by norm_num) (by norm_num)⟩
    norm_num [sepDemand, supplyAt]
  exact (separable_unique_strict (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ))
    (fun _ : Unit => by norm_num) (fun (_ : Unit) (x : ℝ) => (1 : ℝ) / x)
    (fun (_ : Unit) (x : ℝ) hx (y : ℝ) _hy hxy =>
      div_lt_div_of_pos_left one_pos hx hxy) hq hq').symm

/-- NEGATIVE (Stage 425): dropping the named hypothesis `hf`
(strictly decreasing separable demand) in the same `θ = K = 1` one-issue
model: flat demand `1` has equilibria at prices `1` and `2`, so uniqueness
fails. -/
theorem stage425_negative_drop_strictAnti :
    MultiJoint (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ))
        (fun (_ : Unit → ℝ) (_ : Unit) => (1 : ℝ)) (fun _ : Unit => (1 : ℝ)) ∧
      MultiJoint (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ))
        (fun (_ : Unit → ℝ) (_ : Unit) => (1 : ℝ)) (fun _ : Unit => (2 : ℝ)) ∧
      (fun _ : Unit => (1 : ℝ)) ≠ (fun _ : Unit => (2 : ℝ)) := by
  refine ⟨flat_demand_two_equilibria.1, flat_demand_two_equilibria.2, ?_⟩
  intro h
  have h0 := congrFun h ()
  norm_num at h0

end BeyondLogUniqueness

#print axioms BeyondLogUniqueness.separable_unique_strict
#print axioms BeyondLogUniqueness.separable_unique_spending
#print axioms BeyondLogUniqueness.log_is_special
#print axioms BeyondLogUniqueness.log_spending_antitone
#print axioms BeyondLogUniqueness.crra_budget
#print axioms BeyondLogUniqueness.crra_foc
#print axioms BeyondLogUniqueness.crraSave_strictAnti
#print axioms BeyondLogUniqueness.crra_unique
#print axioms BeyondLogUniqueness.flat_demand_two_equilibria
#print axioms BeyondLogUniqueness.stage425_witness_separable_unique
#print axioms BeyondLogUniqueness.stage425_negative_drop_strictAnti
