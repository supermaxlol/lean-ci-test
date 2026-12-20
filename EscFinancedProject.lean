/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import RecognisedReceipts
import ComputeFirmBudgetPath
import ComputeProjectFinanceability
import ComputeClaims

/-!
# The ESC-financed compute project (Stage B2)

Stage B1 derived dated receipts from recognised-and-settled activity; Stage 1149 gave
the compute firm a dated budget whose receipts line was still supplied. This stage
instantiates that line: the project's budget is Stage 1149's `Budget` with receipts
replaced by B1's derived series. Financeability then becomes a statement about the
evidence and settlement process, not about a supplied revenue path. Subscriptions
fund construction only: with `financeIn` zero at every date, solvency holds exactly
when construction, the suppliers' outside option and the buffer for the maximum
cumulative deficit of recognised-and-settled activity fit inside subscriptions
(Stage 1140's criterion, through Stage 1149's bridge). No buyer escrow pre-funding
is assumed; settlement risk stays visible as the receivables gap.

* `esc_budget_identity`: cash evolves by settled receipts plus resale and finance-in
  less all cost lines. Owed-but-unsettled amounts do not appear; there is no other
  inflow.
* `financeable_from_activity` (headline): with opening cash `S - (K + R)` and no
  finance-in after construction, solvency over any horizon is equivalent to
  `K + R + bufferNeeded (net path) ≤ S`, where the net path is built from settled
  receipts. The buffer is the maximum cumulative deficit of recognised-and-settled
  activity.
* `bufferNeeded_antitone`, `recognition_lag_costs_buffer`: pointwise smaller net
  flows need a weakly larger buffer, and delaying a receipt by one date (same total
  recognised) weakly raises the buffer required, strictly when the delayed date is
  the binding deficit. Settlement speed is a financing cost with an exact price:
  the extra subscriptions required.
* `unrecognised_cannot_fund` (NEGATIVE): if nothing is ever recognised, receipts are
  zero however much work was completed (Stage B1), so unavoidable outflows of at
  least `s > 0` per date exhaust every fixed opening cash in finite time, and the
  buffer needed over `n` dates is at least `n * s`. Physical productivity without
  recognition is financially inert.
* `receivables_overstate` (NEGATIVE): booking owed increments instead of settled
  receipts overstates cash at `T` by exactly the growth in receivables; a project
  solvent on the owed basis need not be solvent on the settled basis.
* `competitive_receipts`: at full settlement with receipts `p * B`, replacement
  capex `q * δh * B` and operating cost `c`, net cash is Stage 1126's `cashFlow`;
  at the competitive price `p = q * (δh + ρ)` net cash is the owners' surplus
  `q * ρ * B` each date and financeability reduces to `K + R ≤ S` (Stage 1140
  `nonnegative_replicate_no_buffer` regime). The ESC chain recovers the earlier competitive
  results as its full-recognition, instant-settlement special case.

**Supplied:** the dated book (metering, admission and dispute outcomes, price and
penalty), the non-receipt budget lines, construction subscriptions `S`, construction
cost `K` and outside option `R`. **Derived:** receipts, the net path, the buffer,
and the financeability condition. Receipts may be negative (settled penalties), so
the ESC budget need not satisfy Stage 1149's `Budget.Valid` non-negativity of the
receipts line; no theorem here assumes it.

**Built on.** Stage B1 (`DatedBook`, `receipts`, `receivables`, `owed_increment_eq`,
`unrecognised_unpaid`), Stage 1149 (`Budget`, `budget_identity`, `financeable_budget`,
`one_date_specialisation`), Stage 1140 (`financeable_iff`, `buffer_nonneg_path`,
`nonnegative_replicate_no_buffer` regime, `no_reserve_forever` shape), Stage 1126
(`cashFlow`, `cash_flow`), `FormationLedgerCore` (`bufferNeeded`, `CashSafe`,
`safe_iff_buffer`).

**Status: PARTIAL.** Financeability is derived from recognised-and-settled activity,
but prices, costs and construction subscriptions are supplied, the buyer is assumed
to pay what settles, and settlement is not truth: a certified false job funds the
project identically to a real one (Stage B1 `false_job_funds`), so joining
financeability to truth needs the Stage 1143 audit deterrence condition. Replacement
reserves and distributions from free cash are Stage B3.

**Not claimed.** Price formation, the buyer-side budget, that subscriptions are
chosen by households, governance of price or penalty, or any number about a real
economy.
-/

namespace EscFinancedProject

open scoped BigOperators
open Finset FormationLedgerCore ComputeFirmBudgetPath

variable {P : Type*}

/-- **The ESC project budget**: Stage 1149's budget lines with the receipts line
replaced by Stage B1's derived settled-receipts series. `financeIn` is not zeroed by
definition — construction subscriptions are real; which lines may be nonzero when is
stated as hypotheses in the theorems, not hidden in the definition. -/
def escBudget (b : RecognisedReceipts.DatedBook P) (lines : Budget) : Budget :=
  { lines with receipts := RecognisedReceipts.receipts b }

/-- The net owed increment at date `t`: what booking recognised claims as cash would
put on the receipts line. Used only to measure the overstatement. -/
def owedReceipts (b : RecognisedReceipts.DatedBook P) (t : ℕ) : ℝ :=
  (((RecognisedReceipts.owedDone b (t + 1) : ℤ) - RecognisedReceipts.owedDone b t)
    - ((RecognisedReceipts.owedOutage b (t + 1) : ℤ)
      - RecognisedReceipts.owedOutage b t) : ℝ)

variable {b : RecognisedReceipts.DatedBook P} {lines : Budget}

/-- **The ESC budget identity.** Cash evolves by settled receipts plus resale and
finance-in less input, wage, maintenance, capex and distribution lines. These are
all the inflows: owed-but-unsettled amounts do not appear. -/
theorem esc_budget_identity (t : ℕ) :
    (escBudget b lines).cash (t + 1)
      = (escBudget b lines).cash t + RecognisedReceipts.receipts b t
        + lines.resaleProceeds t + lines.financeIn t
        - lines.inputCost t - lines.wages t - lines.maintenance t
        - lines.capex t - lines.distributions t :=
  budget_identity (b := escBudget b lines) t

/-- The ESC net path: settled receipts and the other inflow lines less all outflows,
date by date. -/
theorem esc_net (t : ℕ) :
    (escBudget b lines).net t
      = RecognisedReceipts.receipts b t + lines.resaleProceeds t + lines.financeIn t
        - lines.inputCost t - lines.wages t - lines.maintenance t
        - lines.capex t - lines.distributions t :=
  rfl

/-- **Headline: financeability from recognised-and-settled activity.** With opening
cash what remains of subscriptions `S` after construction `K` and the outside option
`R`, and no finance-in after construction (subscriptions fund construction only),
solvency over the horizon holds exactly when `K + R` plus the buffer for the net
path built from settled receipts fits inside `S`. The buffer is the maximum
cumulative deficit of recognised-and-settled activity: recognition lag, settlement
lag and reversals all enter through it. -/
theorem financeable_from_activity (S K R : ℝ) (T : ℕ)
    (hcash : lines.cash0 = S - (K + R))
    (_hfin : ∀ t, lines.financeIn t = 0) :
    (escBudget b lines).Solvent T
      ↔ K + R + bufferNeeded ((List.range T).map (escBudget b lines).net) ≤ S :=
  financeable_budget (b := escBudget b lines) S K R T hcash

/-- Reflexivity of the pointwise order on dated net paths. -/
theorem forall₂_le_refl (l : List ℝ) : List.Forall₂ (· ≤ ·) l l := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih => exact List.Forall₂.cons le_rfl ih

/-- **Smaller net flows need a weakly larger buffer.** If one dated net path is
pointwise no larger than another, its required buffer is no smaller. Recognition or
settlement that arrives later or smaller is never cheaper to finance. -/
theorem bufferNeeded_antitone :
    ∀ {xs ys : List ℝ}, List.Forall₂ (· ≤ ·) xs ys →
      bufferNeeded ys ≤ bufferNeeded xs := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases h
    exact le_refl _
  | cons x xs ih =>
    intro ys h
    cases h with
    | cons hxy htail =>
      simp only [bufferNeeded]
      exact max_le_max (le_refl 0) (by linarith [ih htail, hxy])

/-- **Recognition lag costs buffer.** Delaying an amount `d ≥ 0` of receipt from one
date to the next — same total recognised and settled — weakly increases the buffer
required. Settlement speed is a financing cost: the increase is extra subscriptions
that must be raised at construction. -/
theorem recognition_lag_costs_buffer {x y d : ℝ} (hd : 0 ≤ d) (xs : List ℝ) :
    bufferNeeded (x :: y :: xs) ≤ bufferNeeded ((x - d) :: (y + d) :: xs) := by
  have h := (safe_iff_buffer ((x - d) :: (y + d) :: xs)
    (bufferNeeded ((x - d) :: (y + d) :: xs))).mpr le_rfl
  rw [← safe_iff_buffer]
  simp only [CashSafe] at h ⊢
  obtain ⟨hB, hx, htail⟩ := h
  refine ⟨hB, by linarith, ?_⟩
  have heq : bufferNeeded ((x - d) :: (y + d) :: xs) + (x - d) + (y + d)
      = bufferNeeded ((x - d) :: (y + d) :: xs) + x + y := by ring
  rwa [heq] at htail

/-- **The lag cost is strict at a binding deficit date.** If the first date is the
binding deficit (the remaining path needs no buffer) and the delayed amount is
positive, delaying the receipt raises the required buffer by exactly the amount
delayed. This is the dated form of Stage 1140 `start_loss_needs_buffer`. -/
theorem recognition_lag_strict {x y d : ℝ} (hd : 0 < d) (hx : x < 0)
    (xs : List ℝ) (hxs : bufferNeeded (y :: xs) = 0) :
    bufferNeeded ((x - d) :: (y + d) :: xs) = bufferNeeded (x :: y :: xs) + d := by
  have htail : bufferNeeded ((y + d) :: xs) ≤ 0 := by
    have h := bufferNeeded_antitone (xs := y :: xs) (ys := (y + d) :: xs)
      (List.Forall₂.cons (by linarith) (forall₂_le_refl xs))
    rw [hxs] at h
    exact h
  have hge : bufferNeeded (x :: y :: xs) = -x := by
    have hstep : bufferNeeded (x :: y :: xs)
        = max 0 (bufferNeeded (y :: xs) - x) := rfl
    rw [hstep, hxs, max_eq_right (by linarith : (0 : ℝ) ≤ 0 - x), zero_sub]
  have hle : bufferNeeded ((x - d) :: (y + d) :: xs) ≤ -x + d := by
    have htail' : max 0 (bufferNeeded xs - (y + d)) ≤ 0 := htail
    simp only [bufferNeeded]
    exact max_le (by linarith) (by linarith [htail'])
  have hge' : -x + d ≤ bufferNeeded ((x - d) :: (y + d) :: xs) := by
    simp only [bufferNeeded]
    have h0 : (0 : ℝ) ≤ max 0 (bufferNeeded xs - (y + d)) := le_max_left _ _
    exact le_max_of_le_right (by linarith [h0])
  rw [hge]
  linarith [hle, hge']

/-- A net path losing at least `s ≥ 0` every date needs a buffer of at least `n * s`
over `n` dates: the buffer grows at least linearly in the horizon (Stage 1140
`losses_unbounded` shape, as a bound rather than an equality). -/
theorem bufferNeeded_ge_of_losses {s : ℝ} (_hs : 0 ≤ s) :
    ∀ (n : ℕ) (xs : List ℝ), xs.length = n → (∀ x ∈ xs, x ≤ -s) →
      n * s ≤ bufferNeeded xs := by
  intro n
  induction n with
  | zero =>
    intro xs hlen _
    have : xs = [] := List.length_eq_zero_iff.mp hlen
    simp [this, bufferNeeded]
  | succ n ih =>
    intro xs hlen hloss
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      have hlen' : xs.length = n := by simpa using hlen
      have hx : x ≤ -s := hloss x List.mem_cons_self
      have htail := ih xs hlen' fun y hy => hloss y (List.mem_cons_of_mem _ hy)
      simp only [bufferNeeded]
      have hcast : ((n + 1 : ℕ) : ℝ) * s = n * s + s := by push_cast; ring
      rw [hcast]
      exact le_max_of_le_right (by linarith [htail, hx])

/-- **NEGATIVE: unrecognised work cannot fund the project.** If nothing is ever
recognised, settled receipts are exactly zero at every date however much work was
completed (Stage B1 `unrecognised_unpaid`); with no resale or finance-in and
unavoidable outflows of at least `s > 0` per date, cash falls by at least `s` per
date, every fixed opening cash is exhausted in finite time, and the buffer needed
over `n` dates is at least `n * s`. Physical productivity without recognition is
financially inert. -/
theorem unrecognised_cannot_fund {adm upholds closed : ℕ → Prop} {s : ℝ} (hs : 0 < s)
    (hreach : ∀ t, DisputeFinality.Reach adm upholds closed (b.state t))
    (hrecog : ∀ t, (b.state t).recog = ∅)
    (hresale : ∀ t, lines.resaleProceeds t = 0)
    (hfin : ∀ t, lines.financeIn t = 0)
    (hout : ∀ t, s ≤ lines.inputCost t + lines.wages t + lines.maintenance t
      + lines.capex t + lines.distributions t) :
    (∀ T : ℕ, (escBudget b lines).cash T ≤ lines.cash0 - T * s) ∧
      ∃ T : ℕ, ¬ (escBudget b lines).Solvent T ∧
      ∀ n : ℕ, n * s
        ≤ bufferNeeded ((List.range n).map (escBudget b lines).net) := by
  have hnet : ∀ t, (escBudget b lines).net t ≤ -s := by
    intro t
    rw [esc_net, RecognisedReceipts.unrecognised_unpaid b hreach hrecog t,
      hresale t, hfin t]
    linarith [hout t]
  have hbound : ∀ T : ℕ, (escBudget b lines).cash T ≤ lines.cash0 - T * s := by
    intro T
    have hcash : (escBudget b lines).cash T
        = lines.cash0 + ∑ t ∈ Finset.range T, (escBudget b lines).net t := rfl
    rw [hcash]
    have hsum : (∑ t ∈ Finset.range T, (escBudget b lines).net t)
        ≤ ∑ _t ∈ Finset.range T, (-s) :=
      Finset.sum_le_sum fun t _ => hnet t
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    linarith [hsum]
  obtain ⟨T, hT⟩ := exists_nat_gt (lines.cash0 / s)
  refine ⟨hbound, T, ?_, fun n => ?_⟩
  · intro hsolv
    have hclose : 0 ≤ (escBudget b lines).cash T := hsolv T (le_refl T)
    have hTs : lines.cash0 < T * s := by
      have h := (div_lt_iff₀ hs).mp hT
      linarith [h]
    linarith [hbound T, hclose, hTs]
  · apply bufferNeeded_ge_of_losses hs.le n
    · simp
    · intro x hx
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
      exact hnet t

/-- **NEGATIVE: receivables overstate cash by exactly their growth.** A budget that
books owed increments instead of settled receipts overstates cash at `T` by exactly
`receivables T - receivables 0` (Stage B1 `owed_increment_eq`, telescoped). If that
growth exceeds the owed-basis cash, the project is insolvent on the settled basis
however solvent it looked on the owed basis: recognition without settlement funds
nothing. -/
theorem receivables_overstate (T : ℕ) :
    ({ lines with receipts := owedReceipts b } : Budget).cash T
        - (escBudget b lines).cash T
      = RecognisedReceipts.receivables b T - RecognisedReceipts.receivables b 0 ∧
    (({ lines with receipts := owedReceipts b } : Budget).cash T
        < RecognisedReceipts.receivables b T - RecognisedReceipts.receivables b 0 →
      ¬ (escBudget b lines).Solvent T) := by
  have hdiff : ∀ t, owedReceipts b t - RecognisedReceipts.receipts b t
      = RecognisedReceipts.receivables b (t + 1)
        - RecognisedReceipts.receivables b t := by
    intro t
    have h := RecognisedReceipts.owed_increment_eq b t
    unfold owedReceipts
    linarith [h]
  have hsum : (∑ t ∈ Finset.range T, owedReceipts b t)
      - ∑ t ∈ Finset.range T, RecognisedReceipts.receipts b t
      = RecognisedReceipts.receivables b T - RecognisedReceipts.receivables b 0 := by
    rw [← Finset.sum_sub_distrib]
    have hcong : (∑ t ∈ Finset.range T,
          (owedReceipts b t - RecognisedReceipts.receipts b t))
        = ∑ t ∈ Finset.range T,
            (RecognisedReceipts.receivables b (t + 1)
              - RecognisedReceipts.receivables b t) :=
      Finset.sum_congr rfl fun t _ => hdiff t
    rw [hcong, Finset.sum_range_sub]
  have hcash : ({ lines with receipts := owedReceipts b } : Budget).cash T
        - (escBudget b lines).cash T
      = RecognisedReceipts.receivables b T - RecognisedReceipts.receivables b 0 := by
    have hnet : ∀ t, ({ lines with receipts := owedReceipts b } : Budget).net t
        - (escBudget b lines).net t
        = owedReceipts b t - RecognisedReceipts.receipts b t := fun t => by
      show (owedReceipts b t + lines.resaleProceeds t + lines.financeIn t
          - lines.inputCost t - lines.wages t - lines.maintenance t
          - lines.capex t - lines.distributions t)
        - (RecognisedReceipts.receipts b t + lines.resaleProceeds t
          + lines.financeIn t - lines.inputCost t - lines.wages t
          - lines.maintenance t - lines.capex t - lines.distributions t)
        = owedReceipts b t - RecognisedReceipts.receipts b t
      ring
    have h1 : ({ lines with receipts := owedReceipts b } : Budget).cash T
        = lines.cash0
          + ∑ t ∈ Finset.range T,
              ({ lines with receipts := owedReceipts b } : Budget).net t := rfl
    have h2 : (escBudget b lines).cash T
        = lines.cash0 + ∑ t ∈ Finset.range T, (escBudget b lines).net t := rfl
    rw [h1, h2]
    have hsub : (∑ t ∈ Finset.range T,
          ({ lines with receipts := owedReceipts b } : Budget).net t)
        - ∑ t ∈ Finset.range T, (escBudget b lines).net t
        = ∑ t ∈ Finset.range T,
            (owedReceipts b t - RecognisedReceipts.receipts b t) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => hnet t
    have hdiffsum : (∑ t ∈ Finset.range T,
          (owedReceipts b t - RecognisedReceipts.receipts b t))
        = (∑ t ∈ Finset.range T, owedReceipts b t)
          - ∑ t ∈ Finset.range T, RecognisedReceipts.receipts b t :=
      Finset.sum_sub_distrib _ _
    linarith [hsub, hsum, hdiffsum]
  refine ⟨hcash, fun hlt hsolv => ?_⟩
  have hclose : 0 ≤ (escBudget b lines).cash T := hsolv T (le_refl T)
  linarith [hcash, hlt, hclose]

/-- **The competitive special case is recovered.** At full settlement with receipts
`p * B` each date, replacement capex `q * δh * B`, operating cost `c` across the
input, wage and maintenance lines, and no resale, finance-in or distributions, net
cash is Stage 1126's `cashFlow`. At the competitive price `p = q * (δh + ρ)` with
`c = 0`, net cash is the owners' surplus `q * ρ * B` every date, no buffer is needed,
and financeability over any horizon reduces to `K + R ≤ S` — Stage 1140's
`nonnegative_replicate_no_buffer` regime, now derived from settled activity rather than
supplied rent. -/
theorem competitive_receipts {p q δh ρ c B S K R : ℝ}
    (hq : 0 ≤ q) (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    (hrec : ∀ t, RecognisedReceipts.receipts b t = p * B)
    (hresale : ∀ t, lines.resaleProceeds t = 0)
    (hfin : ∀ t, lines.financeIn t = 0)
    (hop : ∀ t, lines.inputCost t + lines.wages t + lines.maintenance t = c)
    (hcapex : ∀ t, lines.capex t = q * δh * B)
    (hdist : ∀ t, lines.distributions t = 0)
    (hcash : lines.cash0 = S - (K + R)) (T : ℕ) :
    (∀ t, (escBudget b lines).net t = ComputeClaims.cashFlow p q δh c B) ∧
      (p = q * (δh + ρ) → c = 0 →
        (∀ t, (escBudget b lines).net t = q * ρ * B) ∧
          ((escBudget b lines).Solvent T ↔ K + R ≤ S)) := by
  have hnet : ∀ t, (escBudget b lines).net t
      = ComputeClaims.cashFlow p q δh c B := by
    intro t
    have hflow := ComputeClaims.cash_flow p q δh c B
    rw [esc_net, hrec t, hresale t, hfin t, hcapex t, hdist t]
    linarith [hflow, hop t]
  refine ⟨hnet, fun hp hc => ?_⟩
  have hsurplus : ∀ t, (escBudget b lines).net t = q * ρ * B := by
    intro t
    rw [hnet t, ComputeClaims.cash_flow, hp, hc]
    ring
  refine ⟨hsurplus, ?_⟩
  rw [financeable_from_activity S K R T hcash hfin]
  have hbuf : bufferNeeded ((List.range T).map (escBudget b lines).net) = 0 :=
    ComputeProjectFinanceability.buffer_nonneg_path _ fun x hx => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
      rw [hsurplus t]
      exact mul_nonneg (mul_nonneg hq hρ) hB
  rw [hbuf, add_zero]

end EscFinancedProject

#print axioms EscFinancedProject.esc_budget_identity
#print axioms EscFinancedProject.esc_net
#print axioms EscFinancedProject.financeable_from_activity
#print axioms EscFinancedProject.forall₂_le_refl
#print axioms EscFinancedProject.bufferNeeded_antitone
#print axioms EscFinancedProject.recognition_lag_costs_buffer
#print axioms EscFinancedProject.recognition_lag_strict
#print axioms EscFinancedProject.bufferNeeded_ge_of_losses
#print axioms EscFinancedProject.unrecognised_cannot_fund
#print axioms EscFinancedProject.receivables_overstate
#print axioms EscFinancedProject.competitive_receipts
