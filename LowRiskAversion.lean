import Mathlib

/-! Stage 567 (draft): utility for risk aversion γ ≤ 1, and why the level floor fails (Gap C, findings 48, 53–55).

Sequential existence (stage 390, `ConsumptionFloor.lean`) is proved for CRRA utility with `γ > 1`, where
`u γ c = −c^(1−γ)/(γ−1) ≤ 0` and `u → −∞` at `0`. That sign gives a consumption floor from utility levels alone.
Gap C asks for `γ ≤ 1`. This stage settles the utility side and pins down the obstruction:

(i) `u_strict`, `u_deriv`, `inada`: for `0 < γ < 1`, `u γ c = c^(1−γ)/(1−γ)` is strictly concave on `[0, ∞)`, has
    derivative `c^(−γ)` at `c > 0`, and the derivative blows up at `0` (Inada). Log utility (`γ = 1`): strict
    concavity and Inada (`log_strict`, `log_inada`). These are the γ-sensitive lemmas finding 48 lists, re-proved.
(ii) `level_floor_fails`: for `0 < γ < 1` and any state probability `π ∈ (0, 1)`, every utility level `U` (for example
     that of the endowment) is reached by a bundle with **zero** consumption in that state. So, unlike `γ > 1`, a
     utility level gives no floor on consumption, which is the formal content of finding 48.

Status: (i), (ii) PROVED. Gap C itself stays OPEN. Finding 55: a floor for `γ ≤ 1` must come from first-order
conditions under equilibrium prices, which needs the stage-390 architecture redesigned (a simplex normalisation of
spot and asset prices at each node), not a parameter change. -/
noncomputable section
open Filter Topology Set

namespace LowRiskAversion

/-- CRRA utility for `γ < 1`. -/
def u (γ c : ℝ) : ℝ := c ^ (1 - γ) / (1 - γ)

theorem u_strict {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) : StrictConcaveOn ℝ (Ici 0) (u γ) := by
  have hk : 0 < 1 - γ := by linarith
  refine ⟨convex_Ici _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have h := (Real.strictConcaveOn_rpow (p := 1 - γ) hk (by linarith)).2 hx hy hxy ha hb hab
  simp only [smul_eq_mul, u] at h ⊢
  have e : a * (x ^ (1 - γ) / (1 - γ)) + b * (y ^ (1 - γ) / (1 - γ))
      = (a * x ^ (1 - γ) + b * y ^ (1 - γ)) / (1 - γ) := by ring
  rw [e]
  exact (div_lt_div_iff_of_pos_right hk).2 h

theorem u_deriv {γ : ℝ} (h1 : γ < 1) {c : ℝ} (hc : 0 < c) : HasDerivAt (u γ) (c ^ (-γ)) c := by
  have hk : (1 - γ) ≠ 0 := by linarith
  have h := (Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hc.ne')).div_const (1 - γ)
  rw [show 1 - γ - 1 = -γ by ring, mul_div_cancel_left₀ _ hk] at h
  exact h

theorem inada {γ : ℝ} (h0 : 0 < γ) : Tendsto (fun c : ℝ => c ^ (-γ)) (𝓝[>] 0) atTop :=
  tendsto_rpow_neg_nhdsGT_zero (by linarith)

theorem log_strict : StrictConcaveOn ℝ (Ioi 0) Real.log := strictConcaveOn_log_Ioi

theorem log_inada : Tendsto (fun c : ℝ => c⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero

theorem u_zero {γ : ℝ} (h1 : γ < 1) : u γ 0 = 0 := by
  simp [u, Real.zero_rpow (show (1 - γ) ≠ 0 by linarith)]

theorem u_unbounded {γ : ℝ} (h1 : γ < 1) (T : ℝ) : ∃ K ≥ 0, T ≤ u γ K := by
  have hk : 0 < 1 - γ := by linarith
  have h : Tendsto (u γ) atTop atTop := (tendsto_rpow_atTop hk).atTop_div_const hk
  obtain ⟨K, h1K, h2K⟩ := ((h.eventually_ge_atTop T).and (eventually_ge_atTop 0)).exists
  exact ⟨K, h2K, h1K⟩

/-- (ii) A utility level gives no floor when `γ < 1`. -/
theorem level_floor_fails {γ : ℝ} (h1 : γ < 1) {π : ℝ} (hπ1 : π < 1) (U : ℝ) :
    ∃ K ≥ 0, U ≤ π * u γ 0 + (1 - π) * u γ K := by
  have hq : 0 < 1 - π := by linarith
  obtain ⟨K, hK0, hK⟩ := u_unbounded h1 (U / (1 - π))
  refine ⟨K, hK0, ?_⟩
  rw [u_zero h1, mul_zero, zero_add]
  rw [div_le_iff₀ hq] at hK
  linarith [mul_comm (u γ K) (1 - π)]

end LowRiskAversion

end

#print axioms LowRiskAversion.u_strict
#print axioms LowRiskAversion.u_deriv
#print axioms LowRiskAversion.inada
#print axioms LowRiskAversion.log_strict
#print axioms LowRiskAversion.log_inada
#print axioms LowRiskAversion.level_floor_fails
