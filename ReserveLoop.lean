import NegishiHetero

/-! Stage 751 (draft): a dynamic path of A3 equilibria with reserve income and NO storage asset (loop integration
of 748/749; 703's note says storage is necessary under joint failure, which holds only without reserve income).

State: savings `S > 0`. Each date `t`, given the realised state sequence `σ`, the date's market is 749's A3
equilibrium at savings `S_t` (weights, positive prices, feasible holdings, first-order conditions, clearing, every
budget `Σ_j q_j u_hj = S_h`). Next savings are a fixed fraction `β > 0` of realised resources:
`S_{t+1,h} = β·(Σ_j R_{σ_t j} u_hj + y_h)`. Since `y_h > 0`, next savings are positive whatever the projects pay,
so no covering condition and no storage asset are needed, even if every project pays zero at some date.
`reserve_loop`: for every state sequence and every positive initial savings such a path exists at all dates.
Not claimed: uniqueness of the path (749 has no uniqueness); the remaining components of 703 (menu, failure,
learned contract values, operating cost, votes) are not merged here; the savings rule is a fixed fraction, not
derived from an intertemporal problem.
Status: PROVED (REPL-clean 2026-12-02). 
Update 2026-12-02: partly closed by later stages: path unique for one issue (752) and for any number of issues (753, 754).
-/
noncomputable section
open scoped BigOperators
open Set Finset
open scoped Classical

namespace ReserveLoop
open MaximumTheorem OverlapUniqueness OverlapHeteroExistence IncomeMultiplier NegishiContinuity NegishiIncome
  NegishiPrice NegishiFace NegishiCommon NegishiHetero

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- A date's A3 equilibrium at savings `S`: weights, prices, holdings. -/
def IsEq (θ K c : J → ℝ) (π : Hh → Sx → ℝ) (R : Sx → J → ℝ) (y S : Hh → ℝ)
    (x : (Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)) : Prop :=
  (∀ h, 0 < x.1 h) ∧ Feas K x.2.2 ∧ (∀ j, 0 < x.2.1 j) ∧
    (∀ h j, resvY (π h) R (x.1 h) (y h) (x.2.2 h) j ≤ x.2.1 j) ∧
    (∀ h j, 0 < x.2.2 h j → resvY (π h) R (x.1 h) (y h) (x.2.2 h) j = x.2.1 j) ∧
    (∀ j, ∑ h, x.2.2 h j = supplyC (θ j) (K j) (c j) (x.2.1 j)) ∧
    ∀ h, ∑ j, x.2.1 j * x.2.2 h j = S h

theorem reserve_loop [Nonempty Hh] [Nonempty J] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) {R : Sx → J → ℝ}
    (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j) {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    {β : ℝ} (hβ : 0 < β) (σ : ℕ → Sx) {S0 : Hh → ℝ} (hS0 : ∀ h, 0 < S0 h) :
    ∃ (S : ℕ → Hh → ℝ) (x : ℕ → (Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)), S 0 = S0 ∧
      ∀ t, (∀ h, 0 < S t h) ∧ IsEq θ K c π R y (S t) (x t) ∧
        ∀ h, S (t + 1) h = β * (W R ((x t).2.2 h) (σ t) + y h) := by
  have hex : ∀ P : {S : Hh → ℝ // ∀ h, 0 < S h}, ∃ x, IsEq θ K c π R y P.1 x := fun P => by
    obtain ⟨w, q, u, hw⟩ := a3_hetero (c := c) hθ hK hπ hπ1 hR hpay hy P.2
    exact ⟨(w, q, u), hw⟩
  choose sel hsel using hex
  let step : ℕ → {S : Hh → ℝ // ∀ h, 0 < S h} → {S : Hh → ℝ // ∀ h, 0 < S h} := fun t P =>
    ⟨fun h => β * (W R ((sel P).2.2 h) (σ t) + y h), fun h => by
      have := wealth_nonneg hR ((hsel P).2.1.1 h) (σ t)
      exact mul_pos hβ (by linarith [hy h])⟩
  let P : ℕ → {S : Hh → ℝ // ∀ h, 0 < S h} := fun t => Nat.rec ⟨S0, hS0⟩ (fun t Pt => step t Pt) t
  exact ⟨fun t => (P t).1, fun t => sel (P t), rfl, fun t => ⟨(P t).2, hsel (P t), fun h => rfl⟩⟩

end ReserveLoop

end

#print axioms ReserveLoop.reserve_loop
