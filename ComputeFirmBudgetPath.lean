/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeAssetRegister
import ComputeCapitalTransition
import ComputeProjectFinanceability
import ComputeClaims
import GridCapacityInvestment

/-!
# The compute firm budget path (Stage 1149)

Stages 1126, 1140 and 1141 each covered a fragment of the compute firm's money account:
one date's cash flow after a replacement reserve (1126), financeability from an opaque
dated net-cash list (1140), identical replacement cycles with constant rent (1141). Stage
1147 derived investment and carried the resource cost of running the stock, and Stage
1148 gave the physical flows — additions, retirement, resale, wear — with no money
attached. This stage is the dated money account those flows enter. One firm, each date:

`cash (t+1) = cash t + receipts + resaleProceeds + financeIn
  - inputCost - wages - maintenance - capex - distributions`,

with a replacement reserve as a sub-account inside cash,
`reserve (t+1) = reserve t + reserveIn - reserveDraw`, constrained by
`0 ≤ reserve t ≤ cash t`. The reserve is an earmarking of cash, not a second pile of
money; that distinction is one of the stage's negative results. Flows dated `t` occur
during date `t` and `cash t` is opening cash; distributions at `t` are netted within the
date, matching Stage 1140's `CashSafe` convention. Convention on inputs: `inputCost` is
the non-labour input payments over Stage 1135's input set; `wages` and `maintenance`
are separate supplied lines outside that set, so the two are never counted twice.

**Supplied:** every dated flow line, opening cash and reserve, owner shares, prices, and
the distribution and reserve policies. **Derived:** the cash and reserve paths, free
cash, horizon accounting, the solvency characterisation and its bridge to Stage 1140,
the distribution bound, the capex funding split against Stage 1147, the replacement
funding condition against Stage 1148, and receipts absorption at competitive prices.

* `budget_identity`, `horizon_accounting`: the dated identity, and its telescoping over
  any horizon — closing cash plus cumulative outflows equals opening cash plus
  cumulative inflows. Capital budget, cash-flow path and budget balance are this one
  identity read three ways.
* `reserve_accounting`, `reserve_integrity`: the reserve path reconciles, and under
  validity plus earmarking no faster than net cash arrives, `0 ≤ reserve t ≤ cash t`
  at every date. Earmarking cannot exceed cash on hand.
* `solvent_iff_cumulative`, `cashSafe_bridge`, `financeable_budget`: solvency over a
  horizon is exactly opening cash covering the maximum cumulative deficit; Stage 1140's
  opaque net-cash list is now constructed from named budget lines, so its
  financeability criterion applies to a fully itemised firm.
* `distributions_bounded`: solvency through the next date bounds the distribution, and
  the total splits to owners by supplied shares (Stage 1126 `claims_conserve`).
* `capex_funded`: capex at Stage 1147's derived investment plus the resource-cost lines
  absorb exactly derived spending `M_t` (Stage 1147 `spending_split`), capex buys
  exactly the register's additions (Stage 1148), and the stock is maintained exactly
  when capex equals the money value of total outflow (Stage 1147 `replacement_iff`).
* `reserve_covers_replacement`: with reserve-in set to the dated replacement need
  `q * (wear + retired + resold)` from Stage 1148's decomposition and reserve draws
  paying capex, replacement is funded from the reserve exactly when cumulative capex
  is covered by opening reserve plus cumulative need.
* `receipts_absorbed`: at Stage 1135 competitive prices receipts are exactly paid to
  input owners, so distributions and capex cannot also be funded from receipts.
* `payout_unfunds_path` (NEGATIVE): distributing the whole operating surplus each date
  while replacement capex recurs makes cash fall by at least the capex floor each date
  and solvency fails in finite time — the dated form of Stage 1141 `payout_unfunds`.
* `reserve_double_count` (NEGATIVE): `cash + reserve` overstates spendable funds by
  exactly the reserve, and a distribution sized against `cash + reserve` leaves closing
  cash at `-reserve`, insolvent whenever the reserve is positive. The money analogue of
  Stage 1148 `no_double_count`.
* `one_date_specialisation`: at one date with the Stage 1126 lines, net cash is Stage
  1126's `cashFlow`.

**Built on.** Stage 1147 (`inv`, `resourceCost`, `spending_split`, `replacement_iff`),
Stage 1148 (register additions and the wear/retired/resold decomposition), Stage 1126
(`cashFlow`, `cash_flow`, `claims_conserve`), Stage 1140 (`financeable_iff`, and
`FormationLedgerCore.CashSafe` / `bufferNeeded` behind it), Stage 1141 (the constant
cycle this dates), Stage 1135 (`ShortRun`, `zero_profit`).

**Status: PARTIAL.** The identity, solvency characterisation and negative boundaries
are proved for the stated budget, but revenue, prices, wages and the distribution and
reserve policies are supplied and no equilibrium is derived: the roadmap objective
"consolidate budget, cash-flow path and firm-budget equilibrium" is two-thirds closed
until Stages 1155 and 1212. Revenue recognition is Wave 8, subscription demand is
Stage 1207, replacement policy choice is Stage 1150.

**Not claimed.** Any number about a real economy.
-/

namespace ComputeFirmBudgetPath

open scoped BigOperators
open Finset FormationLedgerCore

/-- The dated budget lines of the compute firm. Every line is supplied at this stage;
the cash and reserve paths are derived from them. -/
structure Budget where
  receipts       : ℕ → ℝ
  resaleProceeds : ℕ → ℝ
  financeIn      : ℕ → ℝ
  inputCost      : ℕ → ℝ
  wages          : ℕ → ℝ
  maintenance    : ℕ → ℝ
  capex          : ℕ → ℝ
  distributions  : ℕ → ℝ
  reserveIn      : ℕ → ℝ
  reserveDraw    : ℕ → ℝ
  cash0          : ℝ
  reserve0       : ℝ

namespace Budget

/-- Net cash flow during date `t`: inflows less outflows, distributions netted within
the date. The reserve lines do not enter: earmarking moves no money. -/
def net (b : Budget) (t : ℕ) : ℝ :=
  b.receipts t + b.resaleProceeds t + b.financeIn t
    - b.inputCost t - b.wages t - b.maintenance t
    - b.capex t - b.distributions t

/-- Opening cash at date `t`: opening cash plus cumulative net flow before `t`. -/
def cash (b : Budget) (t : ℕ) : ℝ :=
  b.cash0 + ∑ s ∈ Finset.range t, b.net s

/-- The replacement reserve at date `t`: an earmarking inside cash, opening reserve
plus cumulative earmarking less cumulative draws before `t`. -/
def reserve (b : Budget) (t : ℕ) : ℝ :=
  b.reserve0 + ∑ s ∈ Finset.range t, (b.reserveIn s - b.reserveDraw s)

/-- Cash not earmarked for replacement. -/
def freeCash (b : Budget) (t : ℕ) : ℝ := b.cash t - b.reserve t

/-- Solvency through horizon `T`: opening cash is never negative. -/
def Solvent (b : Budget) (T : ℕ) : Prop := ∀ t ≤ T, 0 ≤ b.cash t

/-- Budget validity: every flow line non-negative, the reserve cannot be drawn below
zero, and opening reserve is a non-negative earmarking of opening cash. Solvency is
not assumed; it is characterised below. -/
def Valid (b : Budget) : Prop :=
  (∀ t, 0 ≤ b.receipts t ∧ 0 ≤ b.resaleProceeds t ∧ 0 ≤ b.financeIn t ∧
    0 ≤ b.inputCost t ∧ 0 ≤ b.wages t ∧ 0 ≤ b.maintenance t ∧
    0 ≤ b.capex t ∧ 0 ≤ b.distributions t ∧
    0 ≤ b.reserveIn t ∧ 0 ≤ b.reserveDraw t) ∧
  (∀ t, b.reserveDraw t ≤ b.reserve t + b.reserveIn t) ∧
  0 ≤ b.reserve0 ∧ b.reserve0 ≤ b.cash0

end Budget

variable {b : Budget}

/-- **The dated budget identity.** These are all the lines: nothing else enters or
leaves cash. -/
theorem budget_identity (t : ℕ) :
    b.cash (t + 1) = b.cash t + b.receipts t + b.resaleProceeds t + b.financeIn t
      - b.inputCost t - b.wages t - b.maintenance t
      - b.capex t - b.distributions t := by
  unfold Budget.cash Budget.net
  rw [Finset.sum_range_succ]
  ring

/-- The reserve step identity. -/
theorem reserve_step (t : ℕ) :
    b.reserve (t + 1) = b.reserve t + b.reserveIn t - b.reserveDraw t := by
  unfold Budget.reserve
  rw [Finset.sum_range_succ]
  ring

/-- **Horizon accounting.** Closing cash plus cumulative outflows equals opening cash
plus cumulative inflows, over any horizon. -/
theorem horizon_accounting (T : ℕ) :
    b.cash T + ∑ t ∈ Finset.range T,
        (b.inputCost t + b.wages t + b.maintenance t + b.capex t
          + b.distributions t)
      = b.cash0 + ∑ t ∈ Finset.range T,
          (b.receipts t + b.resaleProceeds t + b.financeIn t) := by
  induction T with
  | zero => simp [Budget.cash]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep := budget_identity (b := b) n
    linarith [ih, hstep]

/-- **Reserve accounting.** Closing reserve plus cumulative draws equals opening
reserve plus cumulative earmarking. -/
theorem reserve_accounting (T : ℕ) :
    b.reserve T + ∑ t ∈ Finset.range T, b.reserveDraw t
      = b.reserve0 + ∑ t ∈ Finset.range T, b.reserveIn t := by
  induction T with
  | zero => simp [Budget.reserve]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep := reserve_step (b := b) n
    linarith [ih, hstep]

/-- **Reserve integrity.** Under validity, and earmarking no faster than net cash
arrives, the reserve stays a non-negative earmarking inside cash at every date. -/
theorem reserve_integrity (hv : b.Valid)
    (hstep : ∀ t, b.reserveIn t - b.reserveDraw t ≤ b.net t) :
    ∀ t, 0 ≤ b.reserve t ∧ b.reserve t ≤ b.cash t := by
  intro t
  induction t with
  | zero =>
    have hcash : b.cash 0 = b.cash0 := by simp [Budget.cash]
    have hres : b.reserve 0 = b.reserve0 := by simp [Budget.reserve]
    rw [hcash, hres]
    exact ⟨hv.2.2.1, hv.2.2.2⟩
  | succ n ih =>
    have hres := reserve_step (b := b) n
    have hcash : b.cash (n + 1) = b.cash n + b.net n := by
      unfold Budget.cash
      rw [Finset.sum_range_succ]
      ring
    have hdraw := hv.2.1 n
    constructor <;> linarith [ih.1, ih.2, hstep n]

/-- **Solvency is a cumulative condition.** The firm is solvent through `T` exactly
when opening cash covers the cumulative net deficit at every date up to `T`. -/
theorem solvent_iff_cumulative (T : ℕ) :
    b.Solvent T ↔ ∀ t ≤ T, 0 ≤ b.cash0 + ∑ s ∈ Finset.range t, b.net s := by
  constructor <;> intro h t ht <;> exact h t ht

/-- Stage 1140's cash-safety recursion over a dated window of budget net flows is the
cumulative solvency condition on that window. -/
theorem cashSafe_range' (k T : ℕ) (b0 : ℝ) :
    CashSafe b0 ((List.range' k T).map b.net) ↔
      ∀ t ≤ T, 0 ≤ b0 + ∑ s ∈ Finset.range t, b.net (k + s) := by
  induction T generalizing k b0 with
  | zero =>
    constructor
    · intro h t ht
      have ht0 : t = 0 := by omega
      subst ht0
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      exact h
    · intro h
      have h0 := h 0 (le_refl 0)
      simp only [Finset.range_zero, Finset.sum_empty, add_zero] at h0
      exact h0
  | succ n ih =>
    have hlist : List.range' k (n + 1) = k :: List.range' (k + 1) n := rfl
    have hsum : ∀ t : ℕ, (∑ s ∈ Finset.range (t + 1), b.net (k + s))
        = b.net k + ∑ s ∈ Finset.range t, b.net (k + 1 + s) := by
      intro t
      rw [Finset.sum_range_succ']
      have hcong : (∑ s ∈ Finset.range t, b.net (k + (s + 1)))
          = ∑ s ∈ Finset.range t, b.net (k + 1 + s) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [show k + (s + 1) = k + 1 + s by omega]
      rw [hcong]
      simp
      ring
    rw [hlist, List.map_cons]
    show (0 ≤ b0 ∧ CashSafe (b0 + b.net k) ((List.range' (k + 1) n).map b.net)) ↔ _
    rw [ih]
    constructor
    · intro h t ht
      rcases Nat.eq_zero_or_pos t with ht0 | htpos
      · subst ht0
        simpa using h.1
      · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        have htail := h.2 t' (by omega)
        rw [hsum t']
        linarith [htail]
    · intro h
      constructor
      · simpa using h 0 (by omega)
      · intro t ht
        have hnext := h (t + 1) (by omega)
        rw [hsum t] at hnext
        linarith [hnext]

/-- **The bridge to Stage 1140.** Cash safety of the budget's dated net path is
solvency of the budget: Stage 1140's opaque net list is now the named lines. -/
theorem cashSafe_bridge (T : ℕ) :
    CashSafe b.cash0 ((List.range T).map b.net) ↔ b.Solvent T := by
  rw [List.range_eq_range']
  constructor
  · intro h
    rw [solvent_iff_cumulative]
    intro t ht
    have htail := (cashSafe_range' (b := b) 0 T b.cash0).mp h t ht
    simpa using htail
  · intro h
    rw [solvent_iff_cumulative] at h
    apply (cashSafe_range' (b := b) 0 T b.cash0).mpr
    intro t ht
    simpa using h t ht

/-- **Financeability of the itemised firm.** With opening cash what remains of
subscriptions `S` after construction `K` and the suppliers' outside option `R`,
solvency over the horizon is Stage 1140's criterion on the budget's net path. -/
theorem financeable_budget (S K R : ℝ) (T : ℕ)
    (hcash : b.cash0 = S - (K + R)) :
    b.Solvent T ↔ K + R + bufferNeeded ((List.range T).map b.net) ≤ S := by
  rw [← cashSafe_bridge, hcash]
  exact ComputeProjectFinanceability.financeable_iff S K R _

/-- **Distributions are bounded by solvency, and split by shares.** Solvency through
the next date bounds what owners can be paid at this date; the total splits to owners
by supplied shares summing to one. -/
theorem distributions_bounded {H : Type*} [Fintype H] (α : H → ℝ)
    (hα : ∑ i, α i = 1) (t : ℕ) (hsolv : b.Solvent (t + 1)) :
    b.distributions t ≤ b.cash t + b.receipts t + b.resaleProceeds t + b.financeIn t
        - b.inputCost t - b.wages t - b.maintenance t - b.capex t ∧
      (∑ i, α i * b.distributions t) = b.distributions t := by
  have hclose : 0 ≤ b.cash (t + 1) := hsolv (t + 1) (le_refl _)
  have hstep := budget_identity (b := b) t
  exact ⟨by linarith [hclose, hstep],
    ComputeClaims.claims_conserve α hα _⟩

/-- **Capex is funded from derived spending.** Capex at Stage 1147's derived investment
plus the resource-cost lines absorb exactly derived spending `M_t`; capex buys exactly
the register's additions; and the stock is maintained exactly when capex equals the
money value of total outflow. -/
theorem capex_funded {ι J : Type*} [Fintype ι] [Fintype J] {A α β K0 : ℝ}
    {r : ComputeAssetRegister.Register J} {q : ℝ} (hq : q ≠ 0)
    (θ lam Kc0 : ℝ) (δw δr δo : ℕ → ℝ)
    (h : JointHouseholdSaving.Households ι K0) (t : ℕ)
    (hcapex : b.capex t = q * ComputeCapitalTransition.inv A α β K0 θ lam q h t)
    (hresource : b.inputCost t + b.maintenance t
      = ComputeCapitalTransition.resourceCost A α β K0 θ lam h t)
    (hadd : (∑ j, r.additions j t)
      = ComputeCapitalTransition.inv A α β K0 θ lam q h t) :
    b.capex t + (b.inputCost t + b.maintenance t)
        = ComputationalOwnershipEquilibrium.M A α β K0 θ h t ∧
      b.capex t = q * (∑ j, r.additions j t) ∧
      (ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h (t + 1)
          = ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h t ↔
        b.capex t = q * (ComputeCapitalTransition.δc δw δr δo t
          * ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h t)) := by
  have hsplit := ComputeCapitalTransition.spending_split (A := A) (α := α)
    (β := β) (K0 := K0) hq θ lam h t
  refine ⟨by linarith [hsplit], by rw [hcapex, hadd], ?_⟩
  rw [ComputeCapitalTransition.replacement_iff (A := A) (α := α) (β := β)
    (K0 := K0) θ lam q Kc0 δw δr δo h t]
  constructor
  · intro hinv
    rw [hcapex, hinv]
  · intro hmoney
    apply mul_left_cancel₀ hq
    rw [← hcapex]
    exact hmoney

/-- **The reserve covers replacement exactly when cumulative capex is covered.** With
reserve-in set to the dated replacement need from Stage 1148's decomposition and
reserve draws paying capex, the reserve never goes negative over a horizon exactly
when cumulative capex fits inside opening reserve plus cumulative need. -/
theorem reserve_covers_replacement {J : Type*} [Fintype J]
    {r : ComputeAssetRegister.Register J} (q : ℝ)
    (hin : ∀ t, b.reserveIn t = q * ((∑ j, r.wear j t)
      + (∑ j, r.retired j t) + (∑ j, r.resold j t)))
    (hdraw : ∀ t, b.reserveDraw t = b.capex t) (T : ℕ) :
    b.reserve T + ∑ t ∈ Finset.range T, b.capex t
        = b.reserve0 + ∑ t ∈ Finset.range T,
            q * ((∑ j, r.wear j t) + (∑ j, r.retired j t)
              + (∑ j, r.resold j t)) ∧
      ((∑ t ∈ Finset.range T, b.capex t) ≤ b.reserve0
          + ∑ t ∈ Finset.range T,
              q * ((∑ j, r.wear j t) + (∑ j, r.retired j t)
                + (∑ j, r.resold j t)) ↔ 0 ≤ b.reserve T) := by
  have hacct := reserve_accounting (b := b) T
  have hdrawsum : (∑ t ∈ Finset.range T, b.reserveDraw t)
      = ∑ t ∈ Finset.range T, b.capex t :=
    Finset.sum_congr rfl fun t _ => hdraw t
  have hinsum : (∑ t ∈ Finset.range T, b.reserveIn t)
      = ∑ t ∈ Finset.range T,
          q * ((∑ j, r.wear j t) + (∑ j, r.retired j t)
            + (∑ j, r.resold j t)) :=
    Finset.sum_congr rfl fun t _ => hin t
  rw [hdrawsum, hinsum] at hacct
  exact ⟨hacct, by constructor <;> intro h <;> linarith [hacct, h]⟩

/-- **Receipts are absorbed at competitive prices.** If each date clears as a Stage
1135 short run, receipts equal input payments exactly and equal spending; the
operating surplus before wages and maintenance is zero, so distributions and capex
must be funded from finance, resale, or opening cash — not from receipts already paid
to input owners. -/
theorem receipts_absorbed {ι : Type*} [Fintype ι]
    {X : ℕ → ι → ℝ} {Msp p Q : ℕ → ℝ} {w : ℕ → ι → ℝ}
    (hM : ∀ t, 0 < Msp t)
    (hE : ∀ t, GridCapacityInvestment.ShortRun (X t) (Msp t) (p t) (Q t) (w t))
    (hrec : ∀ t, b.receipts t = p t * Q t)
    (hin : ∀ t, b.inputCost t = ∑ k, w t k * Q t) :
    ∀ t, b.receipts t = b.inputCost t ∧ b.receipts t = Msp t ∧
      b.net t = b.resaleProceeds t + b.financeIn t - b.wages t
        - b.maintenance t - b.capex t - b.distributions t := by
  intro t
  have hprice : p t = ∑ k, w t k :=
    GridCapacityInvestment.zero_profit (hM t) (hE t)
  have habsorb : b.receipts t = b.inputCost t := by
    rw [hrec t, hin t, ← Finset.sum_mul, ← hprice]
  have hspend : b.receipts t = Msp t := by
    have hp : p t ≠ 0 := ne_of_gt (hE t).p_pos
    rw [hrec t, (hE t).demand]
    field_simp
  refine ⟨habsorb, hspend, ?_⟩
  unfold Budget.net
  linarith [habsorb]

/-- **NEGATIVE: paying out the operating surplus unfunds replacement.** If owners
distribute the whole operating surplus each date while replacement capex of at least
`c > 0` recurs and no finance or resale arrives, cash falls by at least `c` per date
and solvency fails within finite time. No reserve policy repairs a distribution rule
that pays out the sinking fund. -/
theorem payout_unfunds_path {c : ℝ} (hc : 0 < c)
    (hdist : ∀ t, b.distributions t = b.receipts t - b.inputCost t
      - b.wages t - b.maintenance t)
    (hcapex : ∀ t, c ≤ b.capex t)
    (hfin : ∀ t, b.financeIn t = 0)
    (hresale : ∀ t, b.resaleProceeds t = 0) :
    (∀ T : ℕ, b.cash T ≤ b.cash0 - T * c) ∧ ∃ T : ℕ, ¬ b.Solvent T := by
  have hnet : ∀ t, b.net t ≤ -c := by
    intro t
    unfold Budget.net
    rw [hdist t, hfin t, hresale t]
    linarith [hcapex t]
  have hbound : ∀ T : ℕ, b.cash T ≤ b.cash0 - T * c := by
    intro T
    unfold Budget.cash
    have hsum : (∑ s ∈ Finset.range T, b.net s)
        ≤ ∑ _s ∈ Finset.range T, (-c) :=
      Finset.sum_le_sum fun s _ => hnet s
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    linarith [hsum]
  refine ⟨hbound, ?_⟩
  obtain ⟨T, hT⟩ := exists_nat_gt (b.cash0 / c)
  refine ⟨T, fun hsolv => ?_⟩
  have hclose : 0 ≤ b.cash T := hsolv T (le_refl T)
  have hTc : b.cash0 < T * c := by
    have h := (div_lt_iff₀ hc).mp hT
    linarith [h]
  linarith [hbound T, hclose, hTc]

/-- **NEGATIVE: the reserve is not an asset on top of cash.** `cash + reserve`
overstates spendable funds by exactly the reserve, and a distribution sized against
`cash + reserve` leaves closing cash at `-reserve`: insolvent whenever the reserve is
positive. Booking the reserve as spendable double-counts it. -/
theorem reserve_double_count (t : ℕ) (hres : 0 < b.reserve t)
    (hdist : b.distributions t = b.cash t + b.reserve t + b.receipts t
      + b.resaleProceeds t + b.financeIn t - b.inputCost t - b.wages t
      - b.maintenance t - b.capex t) :
    (b.cash t + b.reserve t) - b.cash t = b.reserve t ∧
      b.cash (t + 1) = -b.reserve t ∧ ¬ b.Solvent (t + 1) := by
  have hstep := budget_identity (b := b) t
  have hclose : b.cash (t + 1) = -b.reserve t := by linarith [hstep, hdist]
  refine ⟨by ring, hclose, fun hsolv => ?_⟩
  have hnonneg : 0 ≤ b.cash (t + 1) := hsolv (t + 1) (le_refl _)
  linarith [hclose, hnonneg, hres]

/-- **One date is Stage 1126.** With receipts `p * B`, replacement capex `q * δh * B`,
operating cost `c` across the input, wage and maintenance lines, and no finance,
resale or distributions, net cash is Stage 1126's cash flow after reserve. -/
theorem one_date_specialisation (p q δh c B : ℝ) (t : ℕ)
    (hrec : b.receipts t = p * B)
    (hresale : b.resaleProceeds t = 0)
    (hfin : b.financeIn t = 0)
    (hop : b.inputCost t + b.wages t + b.maintenance t = c)
    (hcapex : b.capex t = q * δh * B)
    (hdist : b.distributions t = 0) :
    b.net t = ComputeClaims.cashFlow p q δh c B := by
  have hflow := ComputeClaims.cash_flow p q δh c B
  unfold Budget.net
  rw [hrec, hresale, hfin, hcapex, hdist]
  linarith [hflow, hop]

end ComputeFirmBudgetPath

#print axioms ComputeFirmBudgetPath.budget_identity
#print axioms ComputeFirmBudgetPath.reserve_step
#print axioms ComputeFirmBudgetPath.horizon_accounting
#print axioms ComputeFirmBudgetPath.reserve_accounting
#print axioms ComputeFirmBudgetPath.reserve_integrity
#print axioms ComputeFirmBudgetPath.solvent_iff_cumulative
#print axioms ComputeFirmBudgetPath.cashSafe_range'
#print axioms ComputeFirmBudgetPath.cashSafe_bridge
#print axioms ComputeFirmBudgetPath.financeable_budget
#print axioms ComputeFirmBudgetPath.distributions_bounded
#print axioms ComputeFirmBudgetPath.capex_funded
#print axioms ComputeFirmBudgetPath.reserve_covers_replacement
#print axioms ComputeFirmBudgetPath.receipts_absorbed
#print axioms ComputeFirmBudgetPath.payout_unfunds_path
#print axioms ComputeFirmBudgetPath.reserve_double_count
#print axioms ComputeFirmBudgetPath.one_date_specialisation
