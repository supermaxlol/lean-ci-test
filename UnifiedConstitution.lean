import JointConstitution
import EnergyConstitution

/-! Stage 832 (draft): 830 and 831 in one theorem, with the cash yield and the foreign share derived.

831 took the energy project's cash yield `y`, the foreign share `β` and the members' contributions `S` as given, and
830 did not contain the energy project. Here one statement has:

* the cash yield `y` per unit of capacity is the value of the optimal energy allocation (815): the allocation `x` is
  feasible and no feasible allocation is worth more;
* the foreign share is the least share that gives the investor its required receipt `Q` from the guaranteed payout
  `M = (y − δ̄) K₀` (813): `β* = Q / M`, and every share giving at least `Q` is at least `β*`;
* the fund's net productive inflow is the evidence term of 830 plus the guaranteed home energy dividend
  `D_f = (1 − β*) M`, and the return `R*` solves `(R* − 1) S(R*) = n` with that inflow, so contributions are chosen
  at a return that includes the energy dividend (827);
* the test, the tranche price and the constitution are as in 830; capacity, dividend and claims evolve date by date
  as in 831.

`unified_constitution` proves all of these at once.

Primitives (stated, not derived): endowments, patiences and other income of households; production `g, A, c` and the
seller's patience; the evidence technology `α, β` and the claim parameters; the energy uses' capacities, values per
unit of capacity and the energy budget; the depreciation bound `δ̄` and starting capacity `K₀`; the investor's required
receipt `Q`; the claims bound `Lmax`, a reserve `T > 0` and the every-path payment criterion (829).

Not claimed: uniqueness; the welfare optimality of `σ*` with other income (830); prices and exchange rates (values
per unit are given); market clearing across funds; a transition between steady states. -/
noncomputable section
open scoped BigOperators
open Finset Set

namespace UnifiedConstitution
open SustainablePayout ClaimsIncentive ConstitutionEquilibrium

theorem unified_constitution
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
    {Lmax T : ℝ} (hL : 0 < Lmax) (hLS : Lmax < IncomeFixedPoint.S δ wv yo 1) (hT : 0 < T) :
    let D := TrancheFromProduction.D g A c
    ∃ x, EnergyAllocation.feasible cp Eg x ∧
      (∀ x', EnergyAllocation.feasible cp Eg x' → EnergyAllocation.value v x' ≤ EnergyAllocation.value v x) ∧
    let y := EnergyAllocation.value v x
    let M := (y - δb) * K0
    let β := Q / M
    -- the least foreign share
    (0 ≤ β ∧ β ≤ 1 ∧ β * M = Q ∧ ∀ β', Q ≤ β' * M → β ≤ β') ∧
    ∃ σs ∈ GeneralEvidence.feas al B k, ∃ R, 1 ≤ R ∧
      let fl := GeneralEvidence.flg πp D wf al be σs
      let Df := (1 - β) * M
      let n := fl + Df
      let S := IncomeFixedPoint.S δ wv yo R
      let I := S + fl + Df
      let P := TrancheFromProduction.pstar (TrancheFromProduction.val δs D)
        (TrancheFromProduction.val (UnanimousTranche.dmin δ) D) S
      let K := ObsolescenceReserve.Kown y (δb / y) δt K0
      let Dt : ℕ → ℝ := fun t => (1 - β) * ((1 - δb / y) * y * K t)
      -- evidence
      ClaimsIncentive.gain (1 - al σs) B k ≤ 0 ∧
      (∀ σ ∈ GeneralEvidence.feas al B k, GeneralEvidence.flg πp D wf al be σ ≤ fl) ∧
      -- contributions at the return that includes the energy dividend
      (R - 1) * S = n ∧
      (∀ h, ∀ τ, 0 ≤ τ → τ < wv h →
        IncomeFixedPoint.U (δ h) (wv h) (yo h) R τ
          ≤ IncomeFixedPoint.U (δ h) (wv h) (yo h) R (IncomeFixedPoint.ts (δ h) (wv h) (yo h) R)) ∧
      -- the tranche
      TrancheFromProduction.val δs D ≤ P ∧ P ≤ S ∧
      (∀ h, 0 ≤ IncomeFixedPoint.ts (δ h) (wv h) (yo h) R / S * TrancheFromProduction.val (δ h) D
        - IncomeFixedPoint.ts (δ h) (wv h) (yo h) R / S * P) ∧
      -- the energy state
      (∀ t, K0 ≤ K t) ∧ (∀ t, Df ≤ Dt t) ∧
      -- the constitution, date by date
      fund (kh Lmax T) I (rh I Lmax T) = I + T ∧ capc I (rh I Lmax T) (kh Lmax T) = Lmax ∧
      ReserveChoice.covers Lmax Lmax T ∧
      (∀ C T', 0 ≤ T' → ReserveChoice.covers Lmax C T' → I - C ≤ I - Lmax) ∧
      (∀ t, pay (kh Lmax T) I (rh I Lmax T) + (Dt t - Df) = S + fl + Dt t - Lmax ∧
        I - Lmax ≤ pay (kh Lmax T) I (rh I Lmax T) + (Dt t - Df)) ∧
      (∀ Rv : ℝ, 0 ≤ Rv → ShockIncidence.shortfall (β * Rv) Rv = 0) := by
  intro D
  obtain ⟨x, hx, hopt⟩ := EnergyAllocation.opt_exists (v := v) hcp hEg
  refine ⟨x, hx, hopt, ?_⟩
  intro y M β
  have hyz : EnergyAllocation.value v z ≤ y := hopt z hz
  have hy0 : 0 < y := by linarith
  have hyδ : δb ≤ y := by linarith
  have hM : 0 < M := mul_pos (by linarith) hK0
  have hQM : Q ≤ M := hQz.trans (mul_le_mul_of_nonneg_right (by linarith) hK0.le)
  have hβ0 : 0 ≤ β := div_nonneg hQ0 hM.le
  have hβ1 : β ≤ 1 := (div_le_one hM).2 hQM
  have hβM : β * M = Q := div_mul_cancel₀ Q hM.ne'
  refine ⟨⟨hβ0, hβ1, hβM, fun β' hβ' => (div_le_iff₀ hM).2 hβ'⟩, ?_⟩
  obtain ⟨σs, hσ, hmax⟩ := GeneralEvidence.best_exists (π := πp) (d := D) (w := wf) hal hbe h1
  have hfl : 0 ≤ GeneralEvidence.flg πp D wf al be σs := hn1.trans (hmax 1 (GeneralEvidence.one_mem h1))
  have hDf : 0 ≤ (1 - β) * M := mul_nonneg (by linarith) hM.le
  obtain ⟨R, hRI, hRe⟩ := IncomeFixedPoint.fixed_point (w := wv) hδ hy (add_nonneg hfl hDf) hS1
  refine ⟨σs, hσ, R, hRI.1, ?_⟩
  intro fl Df n S I P K Dt
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hRI.1
  have hSR : IncomeFixedPoint.S δ wv yo 1 ≤ S := IncomeFixedPoint.S_mono (w := wv) hδ hy one_pos hRI.1
  have hS : 0 < S := hS1.trans_le hSR
  have hcapR : TrancheFromProduction.val δs D ≤ S := hcap.trans hSR
  have hsh : ∀ h, 0 ≤ IncomeFixedPoint.ts (δ h) (wv h) (yo h) R / S := fun h =>
    div_nonneg (IncomeFixedPoint.ts_mem (hδ h) (hw h) hR0 (hy h)).1 hS.le
  have ut := UnanimousTranche.unanimous_trade hδ1 hsh hg hAc hs0 hsf hcapR
  have hLI : Lmax < I := by
    show Lmax < S + GeneralEvidence.flg πp D wf al be σs + (1 - β) * M
    linarith
  have ec := EnergyConstitution.energy_constitution (S := S + fl) (K0 := K0) (δ := δt) (T := T)
    hy0 hyδ hK0.le hδt hβ0 hβ1 hL hT hLI
  obtain ⟨hK, hD, hf, hc, hcov, hpay, hsf'⟩ := ec
  have bw := ReserveChoice.best_worst_case (I := I) hL.le
  exact ⟨GeneralEvidence.ic_on.2 hσ.2, hmax, hRe,
    fun h τ h0 h1 => IncomeFixedPoint.optimal_y (hδ h) (hw h) hR0 (hy h) h0 h1,
    ut.1, ut.2.1, ut.2.2, hK, hD, hf, hc, hcov, bw.2.1, hpay, hsf'⟩

#print axioms UnifiedConstitution.unified_constitution

end UnifiedConstitution
