/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EventsToStates
import ContractsToProduction
import DynamicSettlement
import EndToEnd

/-!
# End-to-end institutional-finance theorem (Stage 1105)

Setting: a history `h`; the evidence rule of Stage 1069 with authorised reporters
`auth`, quorum `k`, window `w`; a book of contracts `cs`; a reachable dispute state `s` and a
run from `s` to a later state `t`; a productive network `A` with ownership margin `π`, wage
`w`, labour `l`; and investment of the settled amount on a bundle `b`.

**Assumptions, stated explicitly.**
1. Honesty: honest reporters report the truth, and fewer than `k` authorised reporters are
   dishonest.
2. Productivity: `A` and `(1 + π) A` are productive.
3. The settled amount `F` at `t` is spent on the bundle `b` each period.

**Theorem `institutional_finance`.** Under these assumptions:
* every recognised event, and so every paid event, happened (Stage 1101);
* what is paid is at most what is final, which is at most what is recognised (Stage 1100);
* the amount settled never falls from `s` to `t`, and no reversed event is ever paid
  (Stage 1104);
* the paid obligations, turned into claims and traded, keep total `F` (Stage 1103);
* units issued at value are worth `F`, capacity converges to `F / δ`, the network has exactly
  one gross output for demand `c0 + F b`, and the value of that demand is owners' residual plus
  wages, with no interest paid (Stage 1103).

`settlement_identity_needed_NEGATIVE` (NEGATIVE): drop the identity between the settled
amount and investment. The conclusion of `settlement_finances_issuance` can then fail.

**Status: PARTIAL. Settlement financing assumes validity, equilibrium and the investment identity. Stage 1121 defines bids from investment. It does not derive independent settlement.
* The settled amount enters production as a given investment stream. It is not derived from
  household choice. Targets 1106 and 1107 address this.
* The link to the Stage 1024 economy of Stage 1028 is `settlement_finances_issuance`: when
  the settled amount at a date equals that date's investment, it equals the saving share of
  output, it is positive, and it buys exactly the issued units `γ_t` at the unit price
  `p_t`. That the settled amount matches investment is assumed, not derived.
* `settlement_finances_issuance_witness`: the joint hypotheses are inhabited. A concrete
  two-type economy (`witnessEconomy`, every unit sold) is valid, its constructed path is an
  equilibrium, and the headline conclusion holds at date `0` for the settled amount taken to
  be that date's investment. The witness does not derive the investment identity for an
  independently given settled amount.
* Disputes need not end. Termination is not assumed or proved.

**Not claimed.** That reporters are honest, that any real platform meets these assumptions, or
any number from simulation or data.
-/

namespace InstitutionalFinance

open EscPrimitives EvidenceAdmission DisputeFinality RightsObligations EventEconomy
  SelfReproduction Filter Topology

variable {A P K : Type*} [DecidableEq K]

theorem institutional_finance {h : List (Event K)} {auth : Finset A} {k wd : ℕ}
    {r : ℕ → A → Bool} {tf : ℕ → ℕ} {upholds closed : ℕ → Prop} {s t : St}
    (hs : Reach (EscTransition.admRule h auth k wd r tf) upholds closed s)
    (hrun : Run (EscTransition.admRule h auth k wd r tf) upholds closed s t)
    (happened : ℕ → Prop) [DecidablePred happened] (honest : A → Prop) [DecidablePred honest]
    (htruth : ∀ i, ∀ a ∈ auth, honest a → r i a = decide (happened i))
    (hfew : (auth.filter fun a => ¬ honest a).card < k)
    (cs : List (Contract P K)) (sold : FinancingClaims.Claim P → Prop) [DecidablePred sold]
    (f : P) {v δ : ℝ} (hv : 0 < v) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (K0 : ℝ)
    {G : Type*} [Fintype G] {M : G → G → ℝ} (hM : ∀ g j, 0 ≤ M g j)
    (hP : Productive M) {π : ℝ} (hπ : 0 ≤ π) (hPπ : Productive (fun j g => (1 + π) * M g j))
    {w : ℝ} (hw : 0 ≤ w) {l : G → ℝ} (hl : ∀ j, 0 ≤ l j) {c0 b : G → ℝ}
    (hc0 : ∀ g, 0 ≤ c0 g) (hb : ∀ g, 0 ≤ b g) :
    let F := payable cs h t.paid
    (∀ i ∈ t.recog, happened i) ∧ (∀ i ∈ t.paid, happened i) ∧
    (F ≤ payable cs h t.fin ∧ payable cs h t.fin ≤ payable cs h t.recog) ∧
    (payable cs h s.paid ≤ F ∧ ∀ i ∈ t.rev, i ∉ t.paid) ∧
    FinancingClaims.total (((book cs h t.paid).map FinancingClaims.ofOblig).map
      fun cl => if sold cl then FinancingClaims.assign cl f else cl) = F ∧
    ((F : ℝ) / v) * v = F ∧
    Tendsto (fun n => CapacityReplacement.K δ F K0 n) atTop (𝓝 ((F : ℝ) / δ)) ∧
    ∃ x p : G → ℝ, (∀ g, 0 ≤ x g) ∧ (∀ g, x g = mulVec M x g + (c0 g + F * b g)) ∧
      (∀ y : G → ℝ, (∀ g, 0 ≤ y g) → (∀ g, y g = mulVec M y g + (c0 g + F * b g)) → y = x) ∧
      (∀ j, 0 ≤ p j) ∧ (∀ j, p j = (1 + π) * vecMul p M j + w * l j) ∧
      ∑ g, p g * (c0 g + F * b g) = π * ∑ j, vecMul p M j * x j + w * ∑ j, l j * x j := by
  intro F
  have ht := DynamicSettlement.reach_run hs hrun
  obtain ⟨hrec, hpaid⟩ := EventsToStates.recognised_happened ht happened honest htruth hfew
  obtain ⟨h1, h2, -, -⟩ := institutional_consistent ht cs h
  obtain ⟨h3, -, h4⟩ := DynamicSettlement.settlement_path hs hrun cs h
  obtain ⟨u, cap, net⟩ :=
    ContractsToProduction.supplied_funding_network_bundle F hv hδ0 hδ1 K0 hM hP hπ hPπ hw hl hc0 hb
  exact ⟨hrec, hpaid, ⟨h1, h2⟩, ⟨h3, h4⟩,
    ContractsToProduction.claims_keep_total cs h t.paid sold f, u, cap, net⟩

theorem settlement_finances_issuance {I : Type*} [Fintype I] {e : ProductiveOwnershipEconomy I}
    (V : e.Valid) {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}
    (hE : e.Equilibrium K L w r γ ℓ x) (t : ℕ) {F : ℝ}
    (hF : F = EnterpriseInvest.invest e.δ (K t) (K (t + 1))) :
    F = IntegratedIssuance.price e.δ (K t) * γ t ∧
      F = e.s * FactorPrices.output e.A e.α (K t) (L t) ∧ 0 < F := by
  obtain ⟨hp, hγ, hpγ, hgoods, -, -⟩ := EndToEnd.issuanceFinances V K L w r γ ℓ x hE t
  refine ⟨hF.trans hpγ.symm, by rw [hF]; linarith, ?_⟩
  rw [hF, ← hpγ]; exact mul_pos hp hγ

/-- Concrete witness economy on two household types: equal masses, leisure
weights, saving weights and initial shares, no non-labour income, and every
unit sold (`lam = 1`). Stages 1121 and 1127 reuse this economy through their
existing imports. -/
noncomputable def witnessEconomy : ProductiveOwnershipEconomy (Fin 2) where
  μ := fun _ => 1
  φ := fun _ => 1
  m := fun _ => 0
  κ := fun _ => 1
  i0 := 0
  A := 1
  α := 1 / 2
  δ := 1 / 2
  s := 1 / 2
  lam := 1
  g := 0
  K0 := 1
  x0 := fun _ => 1 / 2

/-- The witness economy is valid, clause by clause. -/
theorem witnessEconomy_valid : witnessEconomy.Valid where
  hμ := fun _ => by show (0 : ℝ) ≤ 1; norm_num
  hm := fun _ => by show (0 : ℝ) ≤ 0; norm_num
  hφ := fun _ => by show (0 : ℝ) < 1; norm_num
  hκ := fun _ => by show (0 : ℝ) < 1; norm_num
  hα := by show (0 : ℝ) < 1 / 2; norm_num
  hα1 := by show (1 : ℝ) / 2 < 1; norm_num
  hA := by show (0 : ℝ) < 1; norm_num
  hm0 := by show (0 : ℝ) = 0; norm_num
  hμ0 := by show (0 : ℝ) < 1; norm_num
  hδ := by show (0 : ℝ) < 1 / 2; norm_num
  hδ1 := by show (1 : ℝ) / 2 < 1; norm_num
  hs := by show (0 : ℝ) < 1 / 2; norm_num
  hs1 := by show (1 : ℝ) / 2 < 1; norm_num
  hl0 := by show (0 : ℝ) ≤ 1; norm_num
  hl1 := by show (1 : ℝ) ≤ 1; norm_num
  hg := by show (0 : ℝ) < 1 + 0; norm_num
  hdg := by show (0 : ℝ) < 1 / 2 + 0; norm_num
  hK0 := by show (0 : ℝ) < 1; norm_num
  hx0 := ⟨fun _ => by show (0 : ℝ) ≤ 1 / 2; norm_num, by
    norm_num [witnessEconomy, Fin.sum_univ_two]⟩

/-- **Non-vacuity witness for `settlement_finances_issuance`.** The joint
hypotheses are inhabited: the concrete two-type witness economy is valid,
its constructed path is an equilibrium (Stage 1024 `Valid.equilibrium`),
and at date `0` the settled amount taken to be that date's investment
satisfies the headline conclusion. This does not derive the investment
identity for an independently given settled amount. -/
theorem settlement_finances_issuance_witness :
    ∃ (e : ProductiveOwnershipEconomy (Fin 2)) (K L w r γ : ℕ → ℝ)
      (ℓ x : ℕ → Fin 2 → ℝ) (F : ℝ),
      e.Valid ∧ e.Equilibrium K L w r γ ℓ x ∧
        F = EnterpriseInvest.invest e.δ (K 0) (K (0 + 1)) ∧
        F = IntegratedIssuance.price e.δ (K 0) * γ 0 ∧
        F = e.s * FactorPrices.output e.A e.α (K 0) (L 0) ∧ 0 < F :=
  ⟨witnessEconomy, witnessEconomy.capital, witnessEconomy.labour,
    witnessEconomy.wagePath, witnessEconomy.rentPath, witnessEconomy.issuePath,
    witnessEconomy.hoursPath, witnessEconomy.sharesPath,
    EnterpriseInvest.invest witnessEconomy.δ (witnessEconomy.capital 0)
      (witnessEconomy.capital (0 + 1)),
    witnessEconomy_valid, witnessEconomy_valid.equilibrium, rfl,
    settlement_finances_issuance witnessEconomy_valid
      witnessEconomy_valid.equilibrium 0 rfl⟩

/-- NEGATIVE. Drop the settlement identity in `settlement_finances_issuance`.
Use the witness economy and its equilibrium path. Take the settled amount to be zero.
Investment at date zero is positive. So zero is not investment.
The positivity part of the conclusion also fails. -/
theorem settlement_identity_needed_NEGATIVE :
    witnessEconomy.Valid ∧
      witnessEconomy.Equilibrium witnessEconomy.capital witnessEconomy.labour
        witnessEconomy.wagePath witnessEconomy.rentPath witnessEconomy.issuePath
        witnessEconomy.hoursPath witnessEconomy.sharesPath ∧
      ¬ (0 : ℝ) = EnterpriseInvest.invest witnessEconomy.δ
        (witnessEconomy.capital 0) (witnessEconomy.capital (0 + 1)) ∧
      ¬ ((0 : ℝ) = IntegratedIssuance.price witnessEconomy.δ
            (witnessEconomy.capital 0) * witnessEconomy.issuePath 0 ∧
          (0 : ℝ) = witnessEconomy.s *
            FactorPrices.output witnessEconomy.A witnessEconomy.α
              (witnessEconomy.capital 0) (witnessEconomy.labour 0) ∧
          0 < (0 : ℝ)) := by
  obtain ⟨-, -, hpos⟩ := settlement_finances_issuance witnessEconomy_valid
    witnessEconomy_valid.equilibrium 0 rfl
  refine ⟨witnessEconomy_valid, witnessEconomy_valid.equilibrium, ?_, ?_⟩
  · intro h
    rw [← h] at hpos
    exact lt_irrefl 0 hpos
  · intro h
    exact lt_irrefl 0 h.2.2

end InstitutionalFinance

#print axioms InstitutionalFinance.institutional_finance
#print axioms InstitutionalFinance.settlement_finances_issuance
#print axioms InstitutionalFinance.witnessEconomy
#print axioms InstitutionalFinance.witnessEconomy_valid
#print axioms InstitutionalFinance.settlement_finances_issuance_witness
#print axioms InstitutionalFinance.settlement_identity_needed_NEGATIVE
