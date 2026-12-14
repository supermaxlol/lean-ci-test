import NegishiContinuity
import NegishiIncome

/-! Stage 742 (draft): the price step for the reserve-income equilibrium (D1), and the assembled A3 equilibrium.

Built only from theorems already in the program:
(i)   `price_step`: at any maximiser `u` of the weighted planner with income (738), there are prices `q_j > 0` with
      every household's income-adjusted reservation price `resvY` at most `q_j`, equal to `q_j` wherever the
      household holds the issue, and supply clearing `Σ_h u_hj = supplyC(q_j)`. Proof: the planner VI with income
      (738 `planner_vi_y`), restricted to one column as in 490 `sel_exists`, then 490 `column`.
(ii)  `phi_le_one`: the spending share is at most 1.
(iii) `a3_equilibrium`: IF the spending shares at planner maximisers are bounded below by some `phimin > 0`
      (uniformly over positive weights), then there are weights `w`, prices `q` and holdings `u` with: `u` feasible,
      prices positive, reservation prices ≤ prices with equality on held issues, clearing, and every household's
      budget `Σ_j q_j u_hj = S_h`. Weights: 737 `weights_exist` (Brouwer) with 738's continuity; budget: 737
      `negishi_budget`.
Still OPEN (hypothesis of (iii)): the uniform floor `phimin ≤ Φ_h`. The 490 wealth-floor argument bounds `W + y`,
not `W`, so it does not give it.
Status: PROVED (REPL-clean 2026-12-01); the floor hypothesis of (iii) is OPEN. 
Update 2026-12-02: closed by later stages: uniform floor replaced by face condition, then derived from primitives (747, 748, 749).
Update 2026-12-02: the floor hypothesis of (iii) is replaced by the face condition (747), and that condition is derived in 748/749.
-/
noncomputable section
open scoped BigOperators
open Set
open scoped Classical

namespace NegishiPrice
open MaximumTheorem OverlapUniqueness OverlapHeteroExistence IncomeMultiplier NegishiContinuity NegishiIncome

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- (i) Prices supporting a weighted-planner maximiser with income. -/
theorem price_step [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j)
    (hpay : ∀ j, ∃ s, 0 < R s j) {y : Hh → ℝ} (hy : ∀ h, 0 < y h) (w : Pos Hh) {u : Hh → J → ℝ}
    (hu : u ∈ argmax (F θ c π R y) (fun _ => {v | Feas K v}) w) :
    ∃ q : J → ℝ, (∀ j, 0 < q j) ∧ (∀ h j, resvY (π h) R (w.1 h) (y h) (u h) j ≤ q j) ∧
      (∀ h j, 0 < u h j → resvY (π h) R (w.1 h) (y h) (u h) j = q j) ∧
      ∀ j, ∑ h, u h j = supplyC (θ j) (K j) (c j) (q j) := by
  have hf : Feas K u := hu.1
  have hres : ∀ h j, 0 < resvY (π h) R (w.1 h) (y h) (u h) j := fun h j => by
    obtain ⟨s, hs⟩ := hpay j
    have hWy : ∀ t, 0 < W R (u h) t + y h := fun t => by
      have := wealth_nonneg hR (hf.1 h) t; linarith [hy h]
    unfold resvY
    refine mul_pos (w.2 h) (Finset.sum_pos' (fun t _ =>
      div_nonneg (mul_nonneg (hπ h t).le (hR t j)) (hWy t).le) ⟨s, Finset.mem_univ s, ?_⟩)
    exact div_pos (mul_pos (hπ h s) hs) (hWy s)
  have hcol : ∀ j, ∃ q, 0 < q ∧ (∀ h, resvY (π h) R (w.1 h) (y h) (u h) j ≤ q) ∧
      (∀ h, 0 < u h j → resvY (π h) R (w.1 h) (y h) (u h) j = q) ∧
      ∑ h, u h j = supplyC (θ j) (K j) (c j) q := by
    intro j
    refine column (hθ j) (hK j) (fun h => hres h j) (fun h => hf.1 h j) (hf.2 j)
      fun z hz hzK => ?_
    have hv : Feas K (fun h k => if k = j then z h else u h k) := by
      refine ⟨fun h k => ?_, fun k => ?_⟩
      · by_cases hk : k = j
        · simp only [hk, ite_true]; exact hz h
        · simp only [hk, ite_false]; exact hf.1 h k
      · by_cases hk : k = j
        · subst hk; simpa using hzK
        · simp only [hk, ite_false]; exact hf.2 k
    have h1 := planner_vi_y hθ hR hy w hu hv
    rw [Finset.sum_eq_single j] at h1
    · simpa using h1
    · intro k _ hk
      exact Finset.sum_eq_zero fun h _ => by simp [hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  choose q hq0 hqle hqeq hqcl using hcol
  exact ⟨q, hq0, fun h j => hqle j h, fun h j => hqeq j h, hqcl⟩

/-- (ii) The spending share is at most one. -/
lemma phi_le_one {π : Sx → ℝ} (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) {R : Sx → J → ℝ}
    (hR : ∀ s j, 0 ≤ R s j) {y : ℝ} (hy : 0 < y) {u : J → ℝ} (hu : ∀ j, 0 ≤ u j) : phi π R y u ≤ 1 := by
  unfold phi
  rw [← hπ1]
  refine Finset.sum_le_sum fun s _ => ?_
  have hW := wealth_nonneg hR hu s
  have : W R u s / (W R u s + y) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  calc π s * (W R u s / (W R u s + y)) ≤ π s * 1 := mul_le_mul_of_nonneg_left this (hπ s)
    _ = π s := mul_one _

omit [Fintype Hh] in
lemma share_eq (π : Hh → Sx → ℝ) (R : Sx → J → ℝ) (y : Hh → ℝ) (u : Hh → J → ℝ) (h : Hh) :
    share π y (prof R u) h = phi (π h) R (y h) (u h) := rfl

/-- (iii) The A3 equilibrium with reserve income, given a uniform floor on spending shares. -/
theorem a3_equilibrium [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) {R : Sx → J → ℝ}
    (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j) {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    {S : Hh → ℝ} (hS : ∀ h, 0 < S h) {phimin : ℝ} (hm : 0 < phimin)
    (hfloor : ∀ (w : Pos Hh) (u : Hh → J → ℝ), u ∈ argmax (F θ c π R y) (fun _ => {v | Feas K v}) w →
      ∀ h, phimin ≤ phi (π h) R (y h) (u h)) :
    ∃ (w : Hh → ℝ) (q : J → ℝ) (u : Hh → J → ℝ), (∀ h, 0 < w h) ∧ Feas K u ∧ (∀ j, 0 < q j) ∧
      (∀ h j, resvY (π h) R (w h) (y h) (u h) j ≤ q j) ∧
      (∀ h j, 0 < u h j → resvY (π h) R (w h) (y h) (u h) j = q j) ∧
      (∀ j, ∑ h, u h j = supplyC (θ j) (K j) (c j) (q j)) ∧
      ∀ h, ∑ j, q j * u h j = S h := by
  obtain ⟨sel, hsel, -, hsh⟩ := negishi_shares_continuous (c := c) hθ (fun j => (hK j).le) hπ hR hy
  -- extend weights to all of `Hh → ℝ` by flooring at `S`
  let ext : (Hh → ℝ) → Pos Hh := fun v => ⟨fun h => max (v h) (S h), fun h => (hS h).trans_le (le_max_right _ _)⟩
  have hext : Continuous ext :=
    Continuous.subtype_mk (continuous_pi fun h => (continuous_apply h).max continuous_const) _
  let Φ : Hh → (Hh → ℝ) → ℝ := fun h v => share π y (prof R (sel (ext v))) h
  have hΦ1 : ∀ h v, Φ h v ≤ 1 := fun h v =>
    phi_le_one (fun s => (hπ h s).le) (hπ1 h) hR (hy h) ((hsel (ext v)).1.1 h)
  have hΦm : ∀ h v, phimin ≤ Φ h v := fun h v => hfloor (ext v) _ (hsel (ext v)) h
  have hm1 : phimin ≤ 1 := (hΦm (Classical.arbitrary Hh) 0).trans (hΦ1 _ 0)
  obtain ⟨w, hw, hwS⟩ := weights_exist (Φ := Φ) hS hm hm1
    (fun h => ((hsh h).comp hext).continuousOn) (fun h v _ => hΦm h v) (fun h v _ => hΦ1 h v)
  have hwpos : ∀ h, 0 < w h := fun h => (hS h).trans_le (hw h (mem_univ h)).1
  have hextw : ext w = ⟨w, hwpos⟩ := Subtype.ext (funext fun h => max_eq_left (hw h (mem_univ h)).1)
  set u := sel ⟨w, hwpos⟩ with hudef
  have hu := hsel ⟨w, hwpos⟩
  obtain ⟨q, hq0, hqle, hqeq, hqcl⟩ := price_step hθ hK hπ hR hpay hy ⟨w, hwpos⟩ hu
  refine ⟨w, q, u, hwpos, hu.1, hq0, hqle, hqeq, hqcl, fun h => ?_⟩
  have hphi : w h * phi (π h) R (y h) (u h) = S h := by
    have := hwS h
    simp only [Φ, hextw, share_eq] at this
    exact this
  exact negishi_budget (hqeq h) (hu.1.1 h) hphi

end NegishiPrice

end

#print axioms NegishiPrice.price_step
#print axioms NegishiPrice.a3_equilibrium
