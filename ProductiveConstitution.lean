import LossReserve
import TrancheFromProduction
import WelfareObjective

/-! Stage 823 : one productive-finance constitution, derived from primitives in one theorem.

Primitives (nothing else is given):
* households `h`: endowment `w_h > 0`, patience `δ_h > 0` (819);
* production: technology `A > c`, tranche share `g > 0` (820); the fund's patience `δ_f` and the seller's `δ_s`, with
  `0 ≤ δ_s < δ_f < 1`;
* the production process: per date productive with probability at least `π_p`; cost `w_f ≥ 0` on a false accept (804);
* evidence technology: `α(σ) = a (1 − σ)`, `β(σ) = b σ` (821); claim benefit `B ≥ 0`; the claimant's stake `k > 0`;
* loss law: finitely many states with weights `π ≥ 0` and honest claims `L ≥ 0` (818).

Derived inside the theorem:
* contributions `τ*_h = δ_h w_h / (1 + δ_h)` and their total `S*` (819);
* the dividend `D = g (A − c)²/2`, the seller's valuation `v_s = D / (1 − δ_s)`, the fund's valuation, and the Nash
  price `P*` in `[v_s, min v_f S*]` (820; `S*` is the pre-tranche steady fund minus its reserve, the 803 cap);
* the test `σ*`, verification `1 − α(σ*)`, and incentive compatibility at the stake `k` (821);
* the accepted-claims law `L' = (1 − β(σ*)) L`, with mean `E = (1 − b σ*) m` (Part 6: `consistent_E`);
* the expected net productive inflow `n = π_p (1 − β(σ*)) D − α(σ*) (1 − π_p) w_f` and the inflow `I = S* + n`;
* the 806 constitution at capacity `C` and reserve `T ≥ T*`, with the 818 guarantees;
* the 804 expected floor with numerator `n`, for every production process with those rates.

`C` and `T` are not pinned to one number: under fair shares every member's steady receipts are `R* τ*_h` whatever
`C` and `T` are (`fair_return` holds at every `κ`, `ρ`), so in the steady state they are welfare-neutral. What is
derived is the set: `T ≥ T*` and `mean' < C < I`. Choosing a point in it is a choice about risk (818 (iv)), not
about steady welfare.

Not claimed: dynamics beyond the steady state and one shock; heterogeneous fund patience; any test family other than
the linear one; a welfare objective other than the stated one. -/
noncomputable section
open scoped BigOperators
open Finset MeasureTheory

namespace ProductiveConstitution

/-- Part 6: the accepted-claims law has mean `E(σ)` of 821. -/
theorem consistent_E {Ω : Type*} [Fintype Ω] (π L : Ω → ℝ) (b σ : ℝ) :
    LossReserve.mean π (fun ω => (1 - EvidenceMechanism.be b σ) * L ω)
      = EvidenceMechanism.Eacc b σ (LossReserve.mean π L) := by
  unfold LossReserve.mean EvidenceMechanism.Eacc
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun ω _ => by ring)

/-- The capstone. -/
theorem constitution_from_primitives
    {H : Type*} [Fintype H] [Nonempty H] {δ wv : H → ℝ} (hδ : ∀ h, 0 < δ h) (hw : ∀ h, 0 < wv h)
    {g A c δs δf : ℝ} (hg : 0 < g) (hAc : c < A) (hs0 : 0 ≤ δs) (hsf : δs < δf) (hf1 : δf < 1)
    (hcap : TrancheFromProduction.val δs (TrancheFromProduction.D g A c) ≤ ChosenContributions.S δ wv)
    {πp wf a b B k : ℝ} (_hπp0 : 0 ≤ πp) (_hπp1 : πp ≤ 1) (hwf : 0 ≤ wf) (ha : 0 < a) (_ha1 : a ≤ 1) (hb : 0 ≤ b)
    (hb1 : b ≤ 1) (hB : 0 ≤ B) (hk : 0 < k)
    (hR : ∀ σ, EvidenceMechanism.s0 a B k ≤ σ → σ ≤ 1 →
      0 < WelfareObjective.R (ChosenContributions.S δ wv)
        (EvidenceMechanism.fl πp (TrancheFromProduction.D g A c) wf a b σ))
    (hn : 0 ≤ EvidenceMechanism.fl πp (TrancheFromProduction.D g A c) wf a b
      (EvidenceMechanism.sstar πp (TrancheFromProduction.D g A c) wf a b (EvidenceMechanism.s0 a B k)))
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π L : Ω → ℝ} (hπ : ∀ ω, 0 ≤ π ω) (hL : ∀ ω, 0 ≤ L ω) {C T : ℝ} :
    let S := ChosenContributions.S δ wv
    let D := TrancheFromProduction.D g A c
    let vs := TrancheFromProduction.val δs D
    let vf := TrancheFromProduction.val δf D
    let σs := EvidenceMechanism.sstar πp D wf a b (EvidenceMechanism.s0 a B k)
    let n := EvidenceMechanism.fl πp D wf a b σs
    let I := S + n
    let L' : Ω → ℝ := fun ω => (1 - EvidenceMechanism.be b σs) * L ω
    let ρ := ConstitutionEquilibrium.rh I C T
    let κ := ConstitutionEquilibrium.kh C T
    0 < T → LossReserve.mean π L' < C → C < I → LossReserve.tstar L' C ≤ T →
    -- members: chosen contributions are optimal, receipts are the fund return, joining beats storage
    (∀ h, ∀ τ, 0 < τ → τ < wv h →
      ChosenContributions.U (δ h) (wv h) (1 + n / S) τ
        ≤ ChosenContributions.U (δ h) (wv h) (1 + n / S) (ChosenContributions.tstar (δ h) (wv h))) ∧
    (∀ h, FairShares.recv (fun j => ChosenContributions.tstar (δ j) (wv j) / S)
        (fun j => ChosenContributions.tstar (δ j) (wv j) / S) κ ρ (SustainablePayout.fund κ I ρ) h
      = (1 + n / S) * ChosenContributions.tstar (δ h) (wv h)) ∧
    (∀ h, ∀ τ, 0 < τ → τ < wv h →
      ChosenContributions.U (δ h) (wv h) 1 τ
        ≤ ChosenContributions.U (δ h) (wv h) (1 + n / S) (ChosenContributions.tstar (δ h) (wv h))) ∧
    -- the tranche: positive dividend, seller paid at least its valuation, fund pays at most its own
    0 < D ∧ vs < vf ∧ vs ≤ TrancheFromProduction.pstar vs vf S ∧ TrancheFromProduction.pstar vs vf S ≤ min vf S ∧
    -- evidence: false claims do not pay; the test is welfare-best among those that stop false claims
    ClaimsIncentive.gain (1 - EvidenceMechanism.al a σs) B k ≤ 0 ∧
    (∀ σ, EvidenceMechanism.s0 a B k ≤ σ → σ ≤ 1 →
      WelfareObjective.W δ wv (WelfareObjective.R S (EvidenceMechanism.fl πp D wf a b σ))
        ≤ WelfareObjective.W δ wv (WelfareObjective.R S n)) ∧
    -- claims: accepted mean is E(σ*), the constitution pays every state in full and keeps T
    LossReserve.mean π L' = EvidenceMechanism.Eacc b σs (LossReserve.mean π L) ∧
    SustainablePayout.fund κ I ρ = I + T ∧ ClaimsIncentive.capc I ρ κ = C ∧
    SustainablePayout.pay κ I ρ = I - C ∧ (∀ ω, 0 ≤ T - LossReserve.excess L' C ω) ∧
    LossReserve.tailp π L' C ≤ LossReserve.var π L' / (C - LossReserve.mean π L') ^ 2 ∧
    -- reliability: the 804 expected floor with numerator n, for every production process with these rates
    (∀ {Ω₂ : Type} [MeasurableSpace Ω₂] (μ : Measure Ω₂) [IsProbabilityMeasure μ] {Bt : ℕ → Ω₂ → ℝ}
      {Pr Acc : ℕ → Set Ω₂} {cc : ℝ}, 0 ≤ cc → cc < 1 → (∀ t, Integrable (Bt t) μ) →
      (∀ t, MeasurableSet (Pr t)) → (∀ t, MeasurableSet (Acc t)) →
      (∀ t ω, cc * Bt t ω + (Pr t ∩ Acc t).indicator (fun _ => D) ω
        - ((Pr t)ᶜ ∩ Acc t).indicator (fun _ => wf) ω ≤ Bt (t + 1) ω) →
      (∀ t, πp ≤ μ.real (Pr t)) →
      (∀ t, (1 - EvidenceMechanism.be b σs) * μ.real (Pr t) ≤ μ.real (Pr t ∩ Acc t)) →
      (∀ t, μ.real ((Pr t)ᶜ ∩ Acc t) ≤ EvidenceMechanism.al a σs * μ.real (Pr t)ᶜ) →
      ∀ t, min (∫ ω, Bt 0 ω ∂μ) (n / (1 - cc)) ≤ ∫ ω, Bt t ω ∂μ) := by
  intro S D vs vf σs n I L' ρ κ hT hmC hCI hTs
  have hS : 0 < S := ChosenContributions.S_pos hδ hw
  have ev := EvidenceMechanism.evidence_equilibrium (π := πp) (d := D) (w := wf) (b := b)
    (m := LossReserve.mean π L) ha hB hk
  obtain ⟨hlo, hσ1, hic, -, -⟩ := ev
  have hσ0 : 0 ≤ σs := (le_max_left _ _).trans hlo
  have hβ0 : 0 ≤ EvidenceMechanism.be b σs := by unfold EvidenceMechanism.be; positivity
  have hβ1 : EvidenceMechanism.be b σs ≤ 1 := by unfold EvidenceMechanism.be; nlinarith
  have hα0 : 0 ≤ EvidenceMechanism.al a σs := by unfold EvidenceMechanism.al; nlinarith
  have hm0 : 0 ≤ LossReserve.mean π L' := by
    unfold LossReserve.mean
    exact Finset.sum_nonneg (fun ω _ => mul_nonneg (hπ ω) (mul_nonneg (by linarith) (hL ω)))
  have hC : 0 < C := lt_of_le_of_lt hm0 hmC
  have hk' := ConstitutionEquilibrium.kh_mem hT hC
  have hr' := ConstitutionEquilibrium.rh_mem (I := I) hT hCI hC
  have hRn : 0 < 1 + n / S := by have := div_nonneg hn hS.le; linarith
  have tr := TrancheFromProduction.tranche_from_production hg hAc hs0 hsf hf1 hcap
  have lc := LossReserve.loss_constitution hπ hT hCI hmC hC hTs
  refine ⟨fun h τ h0 h1 => ChosenContributions.optimal (hδ h) (hw h) hRn h0 h1,
    ChosenContributions.fair_return hδ hw hk'.1 hk'.2 hr'.1.le,
    fun h τ h0 h1 => (ChosenContributions.join_beats_storage (hδ h) (hw h) hS hn h0 h1).1,
    tr.1, tr.2.2.2.1, tr.2.2.2.2.1, tr.2.2.2.2.2.1, hic,
    fun σ h0 h1 => WelfareObjective.welfare_max hδ hw hS h0 h1 (hR σ h0 h1),
    consistent_E π L b σs, lc.1, lc.2.1, lc.2.2.1, lc.2.2.2.2.1, lc.2.2.2.2.2.1, ?_⟩
  intro Ω₂ _ μ _ Bt Pr Acc cc hc0 hc1 hint hPr hA hstep hπ' hpass hfalse t
  have hnum : n = πp * (1 - EvidenceMechanism.be b σs) * D
      - EvidenceMechanism.al a σs * (1 - πp) * wf := rfl
  rw [hnum]
  exact DerivedReliability.derived_floor μ hc0 hc1 tr.1.le hwf hβ1 hα0 hint hPr hA hstep hπ' hpass hfalse t

#print axioms ProductiveConstitution.consistent_E
#print axioms ProductiveConstitution.constitution_from_primitives

end ProductiveConstitution
