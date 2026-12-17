/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CycleResolution
import DebtCascade
import ComputeProjectViabilityPath
import ComputeAssetRegister
import ComputeSupplierOwnerLossPriority
import RiskAdjustedComputeEquityValuation
import ComputeNetworkShockPropagation
import SolvencyByConstruction
import EndogenousComputeSubscriptions
import FirmComputeInvestmentFunding
import ComputeClaims
import ComputeLiquidityCapitalCallEquilibrium
import ComputeSecondaryOwnershipMarket

/-!
# Compute enterprise resolution (Stage 1215)

When a compute enterprise fails, three different things may have gone
wrong, and they call for different resolutions. It may be balance-sheet
insolvent (dues above the value of the enterprise, Stage 1210), illiquid
(a dated payment need above cash on hand, even at positive value), or
non-viable (Stage 1156's cumulative criterion fails: no continuation path
keeps capacity, solvency and reserve integrity together). This stage
separates the three triggers, states the continuation-versus-liquidation
comparison against register resale proceeds (Stage 1148), accounts for
the limited-liability cap and where the excess loss lands (Stage 402's
cycle resolution, assigned by Stage 1214's waterfall), and states the
contagion form of each financing link (Stage 809's cascade, Stage 1203's
ownership-versus-debt links). Fixed dues appear only as the boundary
comparison that creates default and contagion; no debt instrument or
interest payment is introduced as a financing leg.

**Supplied:** the trigger rule, the Stage 1214 waterfall, Stage 1210
values, the link structure, register and budget paths. **Derived:**
trigger separation, the continuation criterion, loss-cap accounting,
contagion form, the forbearance (zombie continuation) cost, and the
transfer-resolution conditions.

* `resolution_trigger_criteria`: insolvency, illiquidity and
  non-viability are distinct triggers — each exhibited holding without
  the others — and non-viability has a first failure date with the
  binding constraint named (Stage 1156 `failure_date`).
* `continuation_vs_liquidation`: continuation dominates exactly when
  going-concern value net of the required top-up exceeds liquidation
  proceeds; liquidation proceeds are register resale value with the
  seller's loss borne by owners in proportion to shares
  (`resale_proceeds_and_loss`), scrapped units retire at zero running
  value (`scrapped_units_must_retire`), and owner claims reconcile with
  the serviceable stock (`claims_reconcile`) — capacity accounting
  closes, no ghost `Kc`.
* `limited_liability_accounting`: owner loss is capped at equity value
  (`CycleResolution.limitedLoss`), the excess is write-off
  (`CycleResolution.writeOff`, zero exactly under the coverage
  condition), capped loss plus write-off is the whole owner loss
  (`limited_split`), assets plus write-offs equal dues plus residual,
  and the Stage 1214 waterfall assigns the shortfall across supplier,
  replacement and owner legs without changing its total. Limited
  liability shifts loss, signed; it never deletes it.
* `contagion_form`: a fixed-dues link transmits default downstream
  exactly when the upstream shortfall exceeds downstream slack
  (`DebtCascade.contagion_iff`, `default_passes`); pure-equity links
  transmit proportional value loss with no default cascade
  (`own_never_defaults`, Stage 1203 `ownership_vs_debt_links`).
  Financing structure determines contagion form.
* `zombie_continuation_cost`: continuing a non-viable enterprise burns
  reserve at a signed rate — reserve after `T` dates is at most opening
  reserve less `T` times the upkeep floor — the eventual write-off is
  weakly larger as asset value falls, and fixed dues amplify the
  residual claim's dispersion (`SolvencyByConstruction.leverage_amplifies`).
  Forbearance is a transfer from future claimants to current ones,
  quantified.
* `transfer_resolution`: transfer to new owners by primary subscription
  at post-write-off value preserves register capacity and claims
  reconcile (`claims_reconcile`); old owners bear the value decline in
  proportion to shares; new owners entering at fair price gain exactly
  nothing at issue (Stage 1210 `issue_price_anchor`); subscribed funds
  cannot exceed allocated saving plus retained reserve (Stage 1207
  `subscriptions_cannot_exceed_saving`). Resolution without liquidation,
  conditions stated.
* `resolution_not_restoration` (NEGATIVE): when dues exceed assets, no
  resolution outcome — continue, liquidate or transfer — makes the
  write-off vanish or pays dues from assets alone; the cap is exactly
  the shifted amount, and unlimited owner liability can halt the cycle
  only by making owners bear losses beyond equity
  (`CycleResolution.unlimited_liability_can_stop`).
* `liquidity_secondary_resolution_composition`: aggregate liquid wealth
  below the dated need is the illiquidity trigger. No call schedule
  bounded by liquid wealth meets that need (Stage 1211). Secondary
  trade creates no funding top-up (Stage 1213). The write-off remains
  positive under every resolution outcome.
* `bailout_is_transfer` (NEGATIVE): external rescue funds enter as
  someone else's saving — investment equals saving plus retained cash
  (Stage 1173 `funding_identity`), so a rescue counted in compute
  investment is bounded by saving plus retained resources, and a claim
  to pay every leg in full from short receipts violates exhaustion
  (Stage 1214 `priority_not_elimination`).

**Built on.** Stage 402 (`CycleResolution.limitedLoss`, `writeOff`,
`limited_split`, `writeOff_eq_zero_iff`, `unlimited_liability_can_stop`),
Stage 809 (`DebtCascade.contagion_iff`, `default_passes`,
`own_never_defaults`), Stage 1148 (`claims_reconcile`,
`resale_proceeds_and_loss`, `scrapped_units_must_retire`), Stage 1156
(`Viable`, `failure_date`), Stage 1173 (`funding_identity`), Stage 1203
(`ownership_vs_debt_links`), Stage 1207
(`subscriptions_cannot_exceed_saving`), Stage 1210
(`issue_price_anchor`), Stage 1211
(`call_cannot_extract_beyond_liquid`), Stage 1213
(`secondary_creates_no_funding`), Stage 1214 (`waterfall_exhausts`,
`priority_not_elimination`), `SolvencyByConstruction.leverage_amplifies`.

**Status: PARTIAL.** One enterprise plus one-step contagion. The trigger
rule, waterfall, values and link structure are supplied. The composition
theorem binds the illiquidity trigger to Stage 1211 call capacity and
the funding boundary to Stage 1213 secondary trade. The top-up in the
continuation comparison is still supplied, not cleared. The transfer
fair price is still anchored on Stage 1210's issue-price identity. A system
resolution regime (many enterprises resolved jointly, recognition and
appeals, governance of the trigger rule) is Wave 8/9/10. Stochastic
failure mass (Stage 1192) and recovery-versus-restoration dynamics are
not restated here.

**Not claimed.** Any number about a real economy, or that any legal
system adopts these rules.
-/

namespace ComputeEnterpriseResolution

open scoped BigOperators

/-- The three resolution outcomes. -/
inductive ResolutionOutcome
  | continue
  | liquidate
  | transfer

/-- Resolution accounting at the trigger date: liquidation proceeds,
dues falling due, the owners' capped loss and the write-off assigned
to claimants. -/
structure Resolution where
  assets : ℝ
  dues : ℝ
  ownerLoss : ℝ
  writeOff : ℝ

/-- Balance-sheet insolvency: dues above enterprise value. -/
def Insolvent (dues value : ℝ) : Prop := value < dues

/-- Illiquidity: a dated payment need above cash on hand. -/
def Illiquid (cash need : ℝ) : Prop := cash < need

/-- **The three triggers are distinct.** Insolvency without illiquidity,
illiquidity without insolvency, and non-viability (Stage 1156) with
neither — each exhibited — and every non-viable path has a first
failure date with the binding constraint named. -/
theorem resolution_trigger_criteria
    {b : ComputeFirmBudgetPath.Budget} {Kc I δw δr δo : ℕ → ℝ}
    {B : ℝ} :
    (∃ dues value cash need : ℝ,
      Insolvent dues value ∧ ¬ Illiquid cash need) ∧
    (∃ dues value cash need : ℝ,
      Illiquid cash need ∧ ¬ Insolvent dues value) ∧
    (¬ ComputeProjectViabilityPath.Viable b Kc I δw δr δo
        (fun _ => False) B 1 ∧
      ∃ dues value cash need : ℝ,
        ¬ Insolvent dues value ∧ ¬ Illiquid cash need) ∧
    (∀ {Clearing : ℕ → Prop} {T : ℕ},
      ¬ ComputeProjectViabilityPath.Viable b Kc I δw δr δo Clearing
          B T →
        ∃ t ≤ T,
          ((t < T ∧ ¬ Clearing t) ∨ Kc t < B ∨ b.cash t < 0 ∨
            b.cash t < b.reserve t) ∧
          ∀ s < t, ¬ ((s < T ∧ ¬ Clearing s) ∨ Kc s < B ∨
            b.cash s < 0 ∨ b.cash s < b.reserve s)) := by
  refine ⟨⟨10, 8, 5, 3, by norm_num [Insolvent],
      by norm_num [Illiquid]⟩,
    ⟨5, 10, 1, 4, by norm_num [Illiquid],
      by norm_num [Insolvent]⟩,
    ⟨fun h => h.1 0 (by norm_num),
      5, 10, 5, 3, by norm_num [Insolvent],
      by norm_num [Illiquid]⟩,
    fun {Clearing T} h =>
      ComputeProjectViabilityPath.failure_date (b := b) (Kc := Kc)
        (I := I) (δw := δw) (δr := δr) (δo := δo)
        (Clearing := Clearing) (B := B) (T := T) h⟩

/-- **Continuation versus liquidation.** Continuation dominates exactly
when going-concern value net of the required top-up exceeds liquidation
proceeds; the liquidation leg is register resale accounting — resold
units leave the serviceable stock in the date proceeds arrive, the
seller's loss is borne by owners in proportion to shares — scrapped
units retire at zero running value, and owner claims reconcile with
the serviceable stock. -/
theorem continuation_vs_liquidation {J H : Type*} [Fintype J]
    [Fintype H] {r : ComputeAssetRegister.Register J}
    {Kc δc : ℕ → ℝ} (gcValue topUp liqProceeds : ℝ)
    (hr : r.Valid) (α : H → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hαsum : ∑ i, α i = 1) {p q u δh ρ c' : ℝ}
    (hρ : 0 < δh + ρ) (hc : c' ≤ u + q * (δh + ρ)) (hc' : c' < u)
    (t : ℕ)
    (hdec : δc t * Kc t = (∑ j, r.wear j t) + (∑ j, r.retired j t)
      + (∑ j, r.resold j t)) :
    (topUp + liqProceeds < gcValue ↔ liqProceeds < gcValue - topUp) ∧
    ((∑ j, r.resold j t) * HardwareObsolescenceShocks.V u δh ρ c'
        + q * r.Kreg (t + 1) =
      q * (r.Kreg t - (∑ j, r.wear j t) - (∑ j, r.retired j t)
        + (∑ j, r.additions j t))
        - (∑ j, r.resold j t)
          * (q - HardwareObsolescenceShocks.V u δh ρ c')) ∧
    (∑ i, α i * (q * r.Kreg t)) = q * r.Kreg t ∧
    max (HardwareObsolescenceShocks.V u δh ρ c') 0 = 0 := by
  have hresale := ComputeAssetRegister.resale_proceeds_and_loss
    (q := q) (u := u) (δh := δh)
    (ρ := ρ) (c' := c') hr α hα hαsum hρ hc t
  have hclaims := ComputeAssetRegister.claims_reconcile
    (r := r) (Kc := Kc) (δc := δc) α hαsum p q c' t hdec
  have hscrap := ComputeAssetRegister.scrapped_units_must_retire
    (q := q) (u := u) (δh := δh) (ρ := ρ) (c' := c') (S := r.Kreg t)
    α hαsum hρ hc'
  exact ⟨by constructor <;> intro h <;> linarith,
    hresale.1, hclaims.1, hscrap.1⟩

/-- **Limited-liability accounting.** Owner loss is capped at equity
value, the excess is write-off, capped loss plus write-off is the whole
owner loss, assets plus write-offs equal dues plus residual, and the
Stage 1214 waterfall assigns the shortfall across the three legs
without changing its total. -/
theorem limited_liability_accounting (assets dues : ℝ)
    (L B out N : Unit → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (w : ComputeSupplierOwnerLossPriority.Waterfall)
    (hr : 0 ≤ w.receipts) (hs : 0 ≤ w.supplierDue)
    (hp : 0 ≤ w.replacementDue) (ho : 0 ≤ w.ownerDue) :
    CycleResolution.limitedLoss L B out N R hR () ≤ N () * out () ∧
    CycleResolution.limitedLoss L B out N R hR ()
        + CycleResolution.writeOff L B out N R hR ()
      = CycleWaterfall.ownerLoss L B R hR () ∧
    (CycleResolution.writeOff L B out N R hR () = 0 ↔
      CycleWaterfall.ownerLoss L B R hR () ≤ N () * out ()) ∧
    assets + max (dues - assets) 0 = dues + max (assets - dues) 0 ∧
    (w.supplierDue - ComputeSupplierOwnerLossPriority.paySupplier w)
        + (w.replacementDue
          - ComputeSupplierOwnerLossPriority.payReplacement w)
        + (w.ownerDue - ComputeSupplierOwnerLossPriority.payOwner w)
      = max (w.supplierDue + w.replacementDue + w.ownerDue
          - w.receipts) 0 := by
  have hcap : CycleResolution.limitedLoss L B out N R hR ()
      ≤ N () * out () := by
    unfold CycleResolution.limitedLoss
    exact min_le_right _ _
  have hsplit : CycleResolution.limitedLoss L B out N R hR ()
        + CycleResolution.writeOff L B out N R hR ()
      = CycleWaterfall.ownerLoss L B R hR () :=
    CycleResolution.limited_split (J := Unit) L B out N R hR ()
  have hzero := CycleResolution.writeOff_eq_zero_iff (J := Unit)
    L B out N R hR ()
  have hwater := ComputeSupplierOwnerLossPriority.waterfall_exhausts.{0}
    w hr hs hp ho
  refine ⟨hcap, hsplit, hzero, ?_, hwater.2.1⟩
  rcases le_total dues assets with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

/-- **Contagion form is determined by financing structure.** A
fixed-dues link defaults downstream exactly when the upstream shortfall
exceeds downstream slack, and a defaulting enterprise pays the next
strictly less than face; pure-equity links pay at most receipts in
every enterprise, transmit proportional loss downstream without
cut-off, and never pay out more than was earned upstream. -/
theorem contagion_form {Y a P : ℕ → ℝ} {k : ℕ}
    (Pface R1 Y2 D2 : ℝ)
    (hY : ∀ k, 0 ≤ Y k) (ha : ∀ k, 0 < a k) (ha1 : ∀ k, a k ≤ 1)
    (hY0 : 0 < Y 0)
    (hk : Y k + DebtCascade.pD Y P k < P k) :
    (Y2 + min Pface R1 < D2 ↔
      Y2 + Pface - D2 < max (Pface - R1) 0) ∧
    DebtCascade.pD Y P (k + 1) < P k ∧
    (∀ k, DebtCascade.pO Y a (k + 1) ≤ Y k + DebtCascade.pO Y a k) ∧
    (∀ k, 0 < DebtCascade.pO Y a (k + 1)) ∧
    (∀ n, DebtCascade.pO Y a n ≤ ∑ i ∈ Finset.range n, Y i) := by
  have hlinks := ComputeNetworkShockPropagation.ownership_vs_debt_links
    (Y := Y) (a := a) (P := P) (k := k) hY ha ha1 hY0 hk
  exact ⟨DebtCascade.contagion_iff Pface R1 Y2 D2,
    DebtCascade.default_passes (Y := Y) (P := P) (k := k) hk,
    fun k => DebtCascade.own_never_defaults (Y := Y) (a := a) hY
      (fun k => (ha k).le) ha1 k,
    hlinks.1, hlinks.2.1⟩

/-- **Zombie continuation cost.** A non-viable enterprise kept running
burns reserve at least at the upkeep floor each date, so reserve after
`T` dates is at most opening reserve less `T` times the floor; the
eventual write-off is weakly larger at the lower delayed asset value;
and fixed dues amplify the residual claim's dispersion, which is why
the cap binds harder the longer resolution is delayed. -/
theorem zombie_continuation_cost
    {b : ComputeFirmBudgetPath.Budget} {Kc I δw δr δo : ℕ → ℝ}
    {Clearing : ℕ → Prop} {B : ℝ} {T : ℕ}
    (hv : ¬ ComputeProjectViabilityPath.Viable b Kc I δw δr δo
      Clearing B T)
    (reservePath upkeep : ℕ → ℝ) {s : ℝ} (hs : 0 < s)
    (hstep : ∀ t, reservePath (t + 1) = reservePath t - upkeep t)
    (hup : ∀ t, s ≤ upkeep t)
    {dues assetsNow assetsLater : ℝ} (hfall : assetsLater ≤ assetsNow)
    {y y' fixedDue : ℝ} (hb : 0 < fixedDue) (hy' : fixedDue < y')
    (hy : y' < y) :
    ((∃ t < T, ¬ Clearing t) ∨ (∃ t ≤ T, Kc t < B) ∨
        ¬ b.Solvent T ∨ (∃ t ≤ T, b.cash t < b.reserve t)) ∧
    reservePath T ≤ reservePath 0 - T * s ∧
    reservePath (T + 1) < reservePath T ∧
    max (dues - assetsNow) 0 ≤ max (dues - assetsLater) 0 ∧
    y / y' < (y - fixedDue) / (y' - fixedDue) := by
  have hfail : (∃ t < T, ¬ Clearing t) ∨ (∃ t ≤ T, Kc t < B) ∨
      ¬ b.Solvent T ∨ (∃ t ≤ T, b.cash t < b.reserve t) := by
    by_contra hcon
    push Not at hcon
    exact hv ⟨hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2⟩
  have hburn : ∀ T : ℕ, reservePath T ≤ reservePath 0 - T * s := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      have hcast : ((T + 1 : ℕ) : ℝ) * s = T * s + s := by
        push_cast
        ring
      rw [hstep T, hcast]
      have hupT := hup T
      linarith
  have hstrict : reservePath (T + 1) < reservePath T := by
    rw [hstep T]
    have hupT := hup T
    linarith
  refine ⟨hfail, hburn T, hstrict, ?_,
    SolvencyByConstruction.leverage_amplifies y y' fixedDue hb hy' hy⟩
  exact max_le_max (by linarith) le_rfl

/-- **Transfer resolution.** New owners subscribe at post-write-off
value: register capacity is preserved, owner claims reconcile with the
serviceable stock, old owners bear the value decline in proportion to
shares, entry at fair price gains exactly nothing at issue, and
subscribed funds cannot exceed allocated saving plus retained reserve. -/
theorem transfer_resolution {J H ι : Type*} [Fintype J] [Fintype H]
    [Fintype ι] {r : ComputeAssetRegister.Register J}
    {Kc δc : ℕ → ℝ} (α : H → ℝ) (hαsum : ∑ i, α i = 1)
    {p q c : ℝ} (t t' : ℕ) (hcap : r.Kreg t' = r.Kreg t)
    (hdec : δc t * Kc t = (∑ j, r.wear j t) + (∑ j, r.retired j t)
      + (∑ j, r.resold j t))
    {Vpre Vpost V N n π : ℝ} (hN : 0 < N) (hn : 0 < n)
    (hπ : π = V / N)
    (m : EndogenousComputeSubscriptions.SubscriptionMarket ι)
    (hsav : ∀ i, 0 ≤ m.saving i) (halloc : ∀ i, m.alloc i ≤ 1)
    (α' : ι → ℝ) (hα' : ∑ i, α' i = 1) :
    q * r.Kreg t' = q * r.Kreg t ∧
    (∑ i, α i * (q * r.Kreg t)) = q * r.Kreg t ∧
    (∑ i, α i * (Vpre - Vpost)) = Vpre - Vpost ∧
    n * ((V + n * π) / (N + n)) - n * π = 0 ∧
    EndogenousComputeSubscriptions.subscribed m
      ≤ (∑ i, m.saving i) + m.retained := by
  have hclaims := ComputeAssetRegister.claims_reconcile
    (r := r) (Kc := Kc) (δc := δc) α hαsum p q c t hdec
  have hanchor := RiskAdjustedComputeEquityValuation.issue_price_anchor
    V N n π hN hn
  have hbound :=
    EndogenousComputeSubscriptions.subscriptions_cannot_exceed_saving
      m hsav halloc α' hα'
  exact ⟨by rw [hcap], hclaims.1,
    ComputeClaims.claims_conserve α hαsum (Vpre - Vpost),
    hanchor.2.1 hπ, hbound.1⟩

/-- **NEGATIVE: resolution is not restoration.** When dues exceed
assets, every outcome — continue, liquidate or transfer — leaves a
positive write-off and dues cannot be paid from assets alone; the
limited-liability cap shifts exactly the excess over equity, and
unlimited liability can halt the cycle only by making owners bear
losses beyond equity. -/
theorem resolution_not_restoration {assets dues loss equity : ℝ}
    (hshort : assets < dues) (hexcess : equity < loss) :
    (∀ _ : ResolutionOutcome, 0 < max (dues - assets) 0) ∧
    (∀ pay : ℝ, pay ≤ assets → pay < dues) ∧
    max (loss - equity) 0 = loss - equity ∧
    min loss equity = equity ∧
    (∃ (inc : Unit → ℝ) (net : Unit → ℝ) (a : Unit → Unit → ℝ),
      (∀ i, 0 < inc i) ∧ (∀ i j, 0 ≤ a i j) ∧
        CycleIterate.next inc net a () ≤ 0) := by
  exact ⟨fun _ => lt_max_of_lt_left (by linarith),
    fun pay hpay => lt_of_le_of_lt hpay hshort,
    max_eq_left (by linarith), min_eq_right hexcess.le,
    CycleResolution.unlimited_liability_can_stop⟩

/-- **NEGATIVE: a bailout is a transfer.** Rescue funds counted in
compute investment are bounded by household saving plus retained cash
(Stage 1173's funding identity: no investment appears from outside the
economy), making claimants whole costs exactly the shortfall, and no
priority order pays every leg in full from short receipts. -/
theorem bailout_is_transfer {J : Type*} [Fintype J]
    (b : J → ComputeFirmBudgetPath.Budget) (t : ℕ)
    {savings invGoods invComputeCash rescue assets dues : ℝ}
    (hfin : (∑ j, (b j).financeIn t) = savings - invGoods)
    (hcash : (∑ j, (b j).cash (t + 1)) = ∑ j, (b j).cash t)
    (hcapex : (∑ j, (b j).capex t) = invComputeCash)
    (hsav : 0 ≤ savings)
    (hret : 0 ≤ ∑ j, FirmComputeInvestmentFunding.retainedOf (b j) t)
    (hgoods : 0 ≤ invGoods) (hrescue : rescue ≤ invComputeCash)
    (hshort : assets < dues) (hwhole : assets + rescue = dues)
    (w : ComputeSupplierOwnerLossPriority.Waterfall)
    (hr : 0 ≤ w.receipts) (hs : 0 ≤ w.supplierDue)
    (hp : 0 ≤ w.replacementDue) (ho : 0 ≤ w.ownerDue)
    (hwshort : w.receipts
      < w.supplierDue + w.replacementDue + w.ownerDue) :
    invGoods + invComputeCash
        = savings + ∑ j, FirmComputeInvestmentFunding.retainedOf (b j) t ∧
    rescue = dues - assets ∧
    0 < rescue ∧
    rescue ≤ savings
      + ∑ j, FirmComputeInvestmentFunding.retainedOf (b j) t ∧
    ¬ (ComputeSupplierOwnerLossPriority.paySupplier w = w.supplierDue
      ∧ ComputeSupplierOwnerLossPriority.payReplacement w
          = w.replacementDue
      ∧ ComputeSupplierOwnerLossPriority.payOwner w = w.ownerDue) := by
  have hfund := FirmComputeInvestmentFunding.funding_identity
    (savings := savings) (invGoods := invGoods)
    (invComputeCash := invComputeCash) (J := J) b t hfin hcash hcapex hsav hret
  have hpri := ComputeSupplierOwnerLossPriority.priority_not_elimination.{0}
    w hr hs hp ho hwshort
  refine ⟨hfund.2, by linarith, by linarith, by linarith [hfund.2],
    hpri.1⟩

/-- **Composition with Stages 1211 and 1213.** Aggregate liquid wealth
below the dated need is this stage's illiquidity trigger. Stage 1211
then bounds every call schedule by that liquid wealth. Stage 1213
shows secondary trade creates no funding top-up. This stage's
resolution boundary then leaves a positive write-off. -/
theorem liquidity_secondary_resolution_composition {ι : Type*}
    [Fintype ι]
    (c : ComputeLiquidityCapitalCallEquilibrium.CapitalCall ι)
    (hshare : ∑ i, c.share i = 1)
    (m : ComputeSecondaryOwnershipMarket.SecondaryMarket ι)
    (htrade : ∑ i, m.trade i = 0)
    {savings retained invGoods invComputeCash assets dues loss equity : ℝ}
    (hfund : FirmComputeInvestmentFunding.Funding savings retained
      invGoods invComputeCash)
    (hliquid : ∑ i, c.liquid i < c.need)
    (hshort : assets < dues) (hexcess : equity < loss) :
    Illiquid (∑ i, c.liquid i) c.need ∧
    (∀ p : ι → ℝ, (∀ i, p i ≤ c.liquid i) → ∑ i, p i < c.need) ∧
    (∑ i, m.price * m.trade i) = 0 ∧
    (∀ Δ : ℝ, 0 < Δ → ¬ FirmComputeInvestmentFunding.Funding
      savings retained invGoods (invComputeCash + Δ)) ∧
    (∀ _ : ResolutionOutcome, 0 < max (dues - assets) 0) ∧
    (∀ pay : ℝ, pay ≤ assets → pay < dues) := by
  have hcall :=
    ComputeLiquidityCapitalCallEquilibrium.call_cannot_extract_beyond_liquid
      c hshare
  have hsec :=
    ComputeSecondaryOwnershipMarket.secondary_creates_no_funding
      m htrade hfund
  have hres := resolution_not_restoration hshort hexcess
  exact ⟨hliquid,
    fun p hp => lt_of_le_of_lt (hcall.1 p hp) hliquid,
    hsec.1, hsec.2.2.1, hres.1, hres.2.1⟩

end ComputeEnterpriseResolution

#print axioms ComputeEnterpriseResolution.ResolutionOutcome
#print axioms ComputeEnterpriseResolution.Resolution
#print axioms ComputeEnterpriseResolution.Insolvent
#print axioms ComputeEnterpriseResolution.Illiquid
#print axioms ComputeEnterpriseResolution.resolution_trigger_criteria
#print axioms ComputeEnterpriseResolution.continuation_vs_liquidation
#print axioms ComputeEnterpriseResolution.limited_liability_accounting
#print axioms ComputeEnterpriseResolution.contagion_form
#print axioms ComputeEnterpriseResolution.zombie_continuation_cost
#print axioms ComputeEnterpriseResolution.transfer_resolution
#print axioms ComputeEnterpriseResolution.resolution_not_restoration
#print axioms ComputeEnterpriseResolution.bailout_is_transfer
#print axioms ComputeEnterpriseResolution.liquidity_secondary_resolution_composition
