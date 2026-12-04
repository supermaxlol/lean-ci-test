import UnifiedConstitution
import ConstitutionTransition

/-! Stage 838 (draft): a change of regime. The economy runs under old primitives until date `t0` and under new
primitives from then on. Does the constitution carry its obligations across the change and reach a new one?

Old regime: claims bound `L0`, capacity `L0`, reserve `T`, an investor holding a foreign share `β0` of the energy
project's revenue. New regime: any primitives satisfying the hypotheses of 832, with claims bound `L1 > L0`.

`regime_change` proves, in one statement:

(i)   The new constitution exists: an optimal energy allocation at the new values, a best evidence test, and a return
      `R ≥ 1` at which the new contributions solve `(R − 1) S(R) = n` with every household's contribution optimal
      (832 applied to the new primitives; its numbers are unique by 833).
(ii)  Claims across the change: keeping the old capacity for `k` dates after `t0` pays every claims path within the
      changing bound at every date exactly when `k (L1 − L0) ≤ T` (835), and at every date the 806 constitution with
      the capacity then in force pays members `I t − C t`.
(iii) The old investor's claim: an ownership share `β0 ∈ [0, 1]` of revenue has no shortfall on any revenue path,
      however the new regime changes revenue; a fixed claim `Q` falls short at exactly the dates when revenue is below
      `Q` (807). The old share still delivers the investor's required receipt in the new regime iff `β0` is at least
      the new least share `Q / M1`; otherwise the investor bears the change, without default or renegotiation.

Not claimed: that the new primitives satisfy 832's hypotheses (they are stated); the best phase-in length; a path of
prices or exchange rates between regimes (both are given in each regime); welfare of the change. -/
noncomputable section
open scoped BigOperators
open Finset Set

namespace RegimeChange
open SustainablePayout ClaimsIncentive ConstitutionEquilibrium ConstitutionTransition

/-- An ownership share never falls short, on any revenue path. -/
theorem own_survives {β0 : ℝ} (hβ1 : β0 ≤ 1) {Rv : ℕ → ℝ} (hRv : ∀ t, 0 ≤ Rv t) (t : ℕ) :
    ShockIncidence.shortfall (β0 * Rv t) (Rv t) = 0 :=
  ShockIncidence.own_shortfall_zero hβ1 (hRv t)

/-- A fixed claim falls short exactly when revenue is below it. -/
theorem fixed_short_iff (Q : ℝ) (Rv : ℕ → ℝ) (t : ℕ) :
    0 < ShockIncidence.shortfall Q (Rv t) ↔ Rv t < Q :=
  ShockIncidence.shortfall_pos_iff Q (Rv t)

/-- The old share meets the required receipt in the new regime iff it is at least the new least share. -/
theorem old_share_meets {β0 Q M1 : ℝ} (hM : 0 < M1) : Q ≤ β0 * M1 ↔ Q / M1 ≤ β0 := by
  rw [div_le_iff₀ hM]

/-- The change of regime. -/
theorem regime_change
    {H : Type*} [Fintype H] [Nonempty H] {δ wv yo : H → ℝ} (hδ : ∀ h, 0 < δ h) (hδ1 : ∀ h, δ h < 1)
    (hw : ∀ h, 0 < wv h) (hy : ∀ h, 0 < yo h)
    {al be : ℝ → ℝ} (hal : Continuous al) (hbe : Continuous be) {πp wf B k : ℝ} (h1 : al 1 * (B + k) ≤ k)
    {g A c δs : ℝ} (hg : 0 < g) (hAc : c < A) (hs0 : 0 ≤ δs) (hsf : δs < UnanimousTranche.dmin δ)
    (hS1 : 0 < IncomeFixedPoint.S δ wv yo 1)
    (hcap : TrancheFromProduction.val δs (TrancheFromProduction.D g A c) ≤ IncomeFixedPoint.S δ wv yo 1)
    (hn1 : 0 ≤ GeneralEvidence.flg πp (TrancheFromProduction.D g A c) wf al be 1)
    {ι : Type*} [Fintype ι] {cp v : ι → ℝ} {Eg : ℝ} (hcp : ∀ i, 0 ≤ cp i) (hEg : 0 ≤ Eg)
    {z : ι → ℝ} (hz : EnergyAllocation.feasible cp Eg z)
    {δb K0 Q : ℝ} {δt : ℕ → ℝ} (hδb0 : 0 ≤ δb) (hzδ : δb < EnergyAllocation.value v z) (hK0 : 0 < K0)
    (hδt : ∀ t, δt t ≤ δb) (hQ0 : 0 ≤ Q) (hQz : Q ≤ (EnergyAllocation.value v z - δb) * K0)
    {L1 T : ℝ} (hL : 0 < L1) (hLS : L1 < IncomeFixedPoint.S δ wv yo 1) (hT : 0 < T)
    -- the old regime and the switch
    {L0 : ℝ} (hL00 : 0 < L0) (hL01 : L0 < L1) (t0 kk : ℕ)
    {I : ℕ → ℝ} (hI : ∀ t, Cp t0 kk L0 L1 t < I t)
    {β0 : ℝ} (hβ1 : β0 ≤ 1) {Rv : ℕ → ℝ} (hRv : ∀ t, 0 ≤ Rv t) :
    -- (i) the new constitution
    (∃ x, EnergyAllocation.feasible cp Eg x ∧
      (∀ x', EnergyAllocation.feasible cp Eg x' → EnergyAllocation.value v x' ≤ EnergyAllocation.value v x) ∧
      ∃ σs ∈ GeneralEvidence.feas al B k, ∃ R, 1 ≤ R ∧
        (R - 1) * IncomeFixedPoint.S δ wv yo R
          = GeneralEvidence.flg πp (TrancheFromProduction.D g A c) wf al be σs
            + (1 - Q / ((EnergyAllocation.value v x - δb) * K0)) * ((EnergyAllocation.value v x - δb) * K0) ∧
        (∀ h, ∀ τ, 0 ≤ τ → τ < wv h →
          IncomeFixedPoint.U (δ h) (wv h) (yo h) R τ
            ≤ IncomeFixedPoint.U (δ h) (wv h) (yo h) R (IncomeFixedPoint.ts (δ h) (wv h) (yo h) R)) ∧
        (Q ≤ β0 * ((EnergyAllocation.value v x - δb) * K0) ↔
          Q / ((EnergyAllocation.value v x - δb) * K0) ≤ β0)) ∧
    -- (ii) claims across the change
    (coversTV (Lb t0 L0 L1) (Cp t0 kk L0 L1) T ↔ kk * (L1 - L0) ≤ T) ∧
    (∀ t, capc (I t) (rh (I t) (Cp t0 kk L0 L1 t) T) (kh (Cp t0 kk L0 L1 t) T) = Cp t0 kk L0 L1 t ∧
      pay (kh (Cp t0 kk L0 L1 t) T) (I t) (rh (I t) (Cp t0 kk L0 L1 t) T) = I t - Cp t0 kk L0 L1 t) ∧
    -- (iii) the old investor's claim
    (∀ t, ShockIncidence.shortfall (β0 * Rv t) (Rv t) = 0) ∧
    (∀ t, 0 < ShockIncidence.shortfall Q (Rv t) ↔ Rv t < Q) := by
  have hC : ∀ t, 0 < Cp t0 kk L0 L1 t := fun t => by
    unfold Cp; split_ifs <;> linarith
  refine ⟨?_, phase_in t0 kk hL00.le hL01, constitution_tv hT hC hI, own_survives hβ1 hRv,
    fixed_short_iff Q Rv⟩
  have U := UnifiedConstitution.unified_constitution hδ hδ1 hw hy hal hbe h1 hg hAc hs0 hsf hS1 hcap hn1
    hcp hEg hz hδb0 hzδ hK0 hδt hQ0 hQz hL hLS hT
  obtain ⟨x, hx, hopt, -, σs, hσs, R, hR, -, -, hRS, hho, -⟩ := U
  refine ⟨x, hx, hopt, σs, hσs, R, hR, hRS, hho, ?_⟩
  have hyz : EnergyAllocation.value v z ≤ EnergyAllocation.value v x := hopt z hz
  exact old_share_meets (mul_pos (by linarith) hK0)
#print axioms RegimeChange.own_survives
#print axioms RegimeChange.fixed_short_iff
#print axioms RegimeChange.old_share_meets
#print axioms RegimeChange.regime_change

end RegimeChange
