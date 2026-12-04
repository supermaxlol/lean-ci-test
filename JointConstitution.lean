import UnanimousTranche
import GeneralEvidence
import IncomeFixedPoint
import ReserveChoice
import LossReserve

/-! Stage 830 (draft): the companions of 823 inside one theorem.

823 derives the constitution with one fund patience, a linear test family, no other second-date income and one
shock. 824–827 and 829 relax each of these separately. Here they hold together for one economy:

* the evidence technology is any continuous pair `α(σ)`, `β(σ)` (824);
* members have their own patiences `δ_h`, and the fund buys the tranche at a price every member accepts (825);
* members have other second-date income `y_h > 0`, so contributions depend on the return they expect (827);
* claims arrive every date, bounded by `Lmax` (826, 829).

`joint_constitution`: there is a test `σ*` and a return `R*` such that
(i)   false claims do not pay at `σ*`, and `σ*` gives the largest net productive inflow `n` among such tests;
(ii)  `(R* − 1) S(R*) = n`: given `R*`, each member's chosen contribution `τ_h(R*)` is optimal, and the fund pays
      exactly `R*` under fair shares (a rational-expectations equilibrium of the contribution stage);
(iii) the tranche price lies between the seller's valuation and the fund's contributions, and every member, paid
      in proportion to its contribution, gains from the purchase;
(iv)  with capacity `C = Lmax` and any reserve `T > 0`, the 806 constitution has fund `I + T`, capacity `Lmax`, payout
      `I − Lmax` with `I = S(R*) + n`, pays every claims path bounded by `Lmax` in full at every date, and no
      capacity that does so pays more.

Not claimed: `σ*` maximises welfare here (with other income the return `R*` need not be unique, so welfare is not
shown to rise with `n`); uniqueness of `σ*` or `R*`; a dynamic transition between steady states; the energy-to-compute
fund (807–817) is not part of this theorem. The every-path criterion is stated, not derived (829). -/
noncomputable section
open scoped BigOperators
open Finset Set

namespace JointConstitution
open SustainablePayout ClaimsIncentive ConstitutionEquilibrium

theorem joint_constitution
    {H : Type*} [Fintype H] [Nonempty H] {δ wv y : H → ℝ} (hδ : ∀ h, 0 < δ h) (hδ1 : ∀ h, δ h < 1)
    (hw : ∀ h, 0 < wv h) (hy : ∀ h, 0 < y h)
    {al be : ℝ → ℝ} (hal : Continuous al) (hbe : Continuous be) {πp wf B k : ℝ} (h1 : al 1 * (B + k) ≤ k)
    {g A c δs : ℝ} (hg : 0 < g) (hAc : c < A) (hs0 : 0 ≤ δs) (hsf : δs < UnanimousTranche.dmin δ)
    (hS1 : 0 < IncomeFixedPoint.S δ wv y 1)
    (hcap : TrancheFromProduction.val δs (TrancheFromProduction.D g A c) ≤ IncomeFixedPoint.S δ wv y 1)
    (hn1 : 0 ≤ GeneralEvidence.flg πp (TrancheFromProduction.D g A c) wf al be 1)
    {Lmax T : ℝ} (hL : 0 < Lmax) (hT : 0 < T) :
    let D := TrancheFromProduction.D g A c
    ∃ σs ∈ GeneralEvidence.feas al B k, ∃ R ∈ Icc (1 : ℝ) (1 + GeneralEvidence.flg πp D wf al be σs /
        IncomeFixedPoint.S δ wv y 1),
      let n := GeneralEvidence.flg πp D wf al be σs
      let S := IncomeFixedPoint.S δ wv y R
      let I := S + n
      let P := TrancheFromProduction.pstar (TrancheFromProduction.val δs D)
        (TrancheFromProduction.val (UnanimousTranche.dmin δ) D) S
      -- (i) evidence
      ClaimsIncentive.gain (1 - al σs) B k ≤ 0 ∧
      (∀ σ ∈ GeneralEvidence.feas al B k, GeneralEvidence.flg πp D wf al be σ ≤ n) ∧
      -- (ii) contributions and the return
      (R - 1) * S = n ∧
      (∀ h, ∀ τ, 0 ≤ τ → τ < wv h →
        IncomeFixedPoint.U (δ h) (wv h) (y h) R τ
          ≤ IncomeFixedPoint.U (δ h) (wv h) (y h) R (IncomeFixedPoint.ts (δ h) (wv h) (y h) R)) ∧
      -- (iii) the tranche
      TrancheFromProduction.val δs D ≤ P ∧ P ≤ S ∧
      (∀ h, 0 ≤ IncomeFixedPoint.ts (δ h) (wv h) (y h) R / S * TrancheFromProduction.val (δ h) D
        - IncomeFixedPoint.ts (δ h) (wv h) (y h) R / S * P) ∧
      -- (iv) the reserve and payout
      (Lmax < I →
        fund (kh Lmax T) I (rh I Lmax T) = I + T ∧ capc I (rh I Lmax T) (kh Lmax T) = Lmax ∧
        pay (kh Lmax T) I (rh I Lmax T) = I - Lmax ∧ ReserveChoice.covers Lmax Lmax T ∧
        ∀ C T', 0 ≤ T' → ReserveChoice.covers Lmax C T' → I - C ≤ I - Lmax) := by
  intro D
  obtain ⟨σs, hσ, hmax⟩ := GeneralEvidence.best_exists (π := πp) (d := D) (w := wf) hal hbe h1
  have hn : 0 ≤ GeneralEvidence.flg πp D wf al be σs := hn1.trans (hmax 1 (GeneralEvidence.one_mem h1))
  obtain ⟨R, hRI, hRe⟩ := IncomeFixedPoint.fixed_point (w := wv) hδ hy hn hS1
  refine ⟨σs, hσ, R, hRI, ?_⟩
  intro n S I P
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hRI.1
  have hSR : IncomeFixedPoint.S δ wv y 1 ≤ S := IncomeFixedPoint.S_mono (w := wv) hδ hy one_pos hRI.1
  have hS : 0 < S := hS1.trans_le hSR
  have hcapR : TrancheFromProduction.val δs D ≤ S := hcap.trans hSR
  have hsh : ∀ h, 0 ≤ IncomeFixedPoint.ts (δ h) (wv h) (y h) R / S := fun h =>
    div_nonneg (IncomeFixedPoint.ts_mem (hδ h) (hw h) hR0 (hy h)).1 hS.le
  have ut := UnanimousTranche.unanimous_trade hδ1 hsh hg hAc hs0 hsf hcapR
  refine ⟨GeneralEvidence.ic_on.2 hσ.2, hmax, hRe,
    fun h τ h0 h1 => IncomeFixedPoint.optimal_y (hδ h) (hw h) hR0 (hy h) h0 h1,
    ut.1, ut.2.1, ut.2.2, fun hLI => ?_⟩
  have hk := kh_mem hT hL
  have hr := rh_mem (I := I) hT hLI hL
  have hpc := pay_add_cap (I := I) hk.1 hk.2 hr.1.le
  have hc := capc_hat (I := I) hT hLI hL
  have bw := ReserveChoice.best_worst_case (I := I) hL.le
  exact ⟨fund_hat hT hLI hL, hc, by linarith, bw.1 T hT.le, bw.2.1⟩

#print axioms JointConstitution.joint_constitution

end JointConstitution
