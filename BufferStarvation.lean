/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ExitPrimitive
import ZeroCapitalExit
import WorkerCapital
import ComputeLiquidityCapitalCallEquilibrium

/-!
# Buffer starvation (Stage 1306)

Stage 1303 priced leaving: an agent leaves, in preference, iff
the gain exceeds the exit cost. Stage 1304 is about whether
staying is optimal. This stage is about a different constraint:
funding the cost at all. An agent whose liquid buffer is below
the exit cost cannot leave even when the gain strictly exceeds
the cost — wants to, cannot pay. Liquidity lock-in is distinct
from optimality lock-in (1304) and from coordination lock-in
(1305), and the three are not merged here or in the capstone.

`ActuallyLeaves` is preference plus funding: Stage 1303
`Leaves` and `exitCost i ≤ buffer i`. `BufferLocked` is
preference without funding. The threshold is exact
(`actuallyLeaves_iff`): actually leaving is gain above cost and
buffer at least cost, monotone in the buffer
(`actuallyLeaves_mono_buffer`). No payment schedule bounded by
the buffer meets a cost above it (`exit_payment_cannot_exceed_buffer`,
Stage 1211 `call_cannot_extract_beyond_liquid` transported to a
one-agent call): penalties and threats do not create cash.

The zero-capital worker is the extreme case. Stage 1129
`no_capital_stays` and `share_frozen`: capital starting at zero
stays zero at every date, so the buffer is zero at every date
and any positive exit cost locks the worker in by construction,
whatever the gain (`zero_capital_buffer_locked`). Stage 1260
`zero_absorbing_no_grant` gives the same on the joined share
path at full pro rata: share zero, holdings zero, buffer zero
(`zero_share_buffer_locked`). The escape that does not require
a pre-existing buffer is the issuance grant floor of Stage
1260: one grant date gives holdings at least the explicit
floor times aggregate capital, and when that covers the exit
cost the exit is funded (`grant_floor_funds_exit`, floor size
needed stated as the covering inequality).

Two NEGATIVEs. `wanting_not_leaving`: strict gain above cost,
strict desire to leave, no move — and this agent is not
`LockedIn` in Stage 1303's sense either, since staying is not
preferred. `observed_stay_not_contentment`: the same incumbent,
cost and buffer exhibit one agent who wants to leave and
cannot fund it and one who is locked in by preference; the
observed stay is identical, so preference data read off staying
misreads the first as contentment. `credit_for_exit_reintroduces_debt`:
borrowing the shortfall is interest-bearing debt — a positive
fixed obligation above the amount borrowed at any gross rate
above one, whose premium can exceed the whole net gain from
leaving. Exit financed by debt is the R1 regime of Milestone 8;
its incidence is Stage 1296's subject, named here, not assumed
away.

**Results.** `CanFund`, `ActuallyLeaves`, `BufferLocked`
definitions; `actuallyLeaves_iff`, `buffer_locked_iff`,
`actuallyLeaves_mono_buffer`,
`exit_payment_cannot_exceed_buffer` (Stage 1211 transport);
NEGATIVE `wanting_not_leaving`, NEGATIVE
`observed_stay_not_contentment`; `zero_capital_buffer_locked`
(Stage 1129), `zero_share_buffer_locked` (Stage 1260),
`grant_floor_funds_exit` (Stage 1260 floor); NEGATIVE
`credit_for_exit_reintroduces_debt`; `buffer_starvation_witness`
(buffer `1/2`, cost `2`, gain `3`; buffer `2` variant leaves;
zero-capital worker at Stage 1260 numbers).

**Built on.** Stage 1303 (`ExitPrimitive.Leaves`, `LockedIn`,
`gain`, `leaves_iff_gain_gt`), Stage 1211
(`ComputeLiquidityCapitalCallEquilibrium.call_cannot_extract_beyond_liquid`),
Stage 1129 (`WorkerCapital.no_capital_stays`, `share_frozen`),
Stage 1260 (`ZeroCapitalExit.zero_absorbing_no_grant`,
`grant_exit_shares`, `holdings`, `zero_exit_witness`).

**Status: PARTIAL.** The funding threshold and transports are
proved as stated; buffer, values and exit cost are supplied
primitives, and no buffer accumulation dynamics is derived —
where the buffer comes from is not modelled here. Draft, not
yet compiled; CI is the first compiler. Manifest, lakefile and
axiom-log entries follow CI confirmation.

**Not claimed.** That staying is optimal (1304), that a
population coordinates (1305), that governance protects the
incumbent (1307), that credit for exit is available or priced
in equilibrium (Milestone 8), or any number about a real
economy. Entry and exit of types remains open, as Stage 1260
states.
-/

namespace BufferStarvation

variable {I : Type*}

/-- The agent can fund the exit cost from its liquid buffer.
Funding is a dated cash condition, not a value condition:
Stage 1211's distinction, applied to leaving. -/
def CanFund (exitCost buffer : I → ℝ) (i : I) : Prop :=
  exitCost i ≤ buffer i

#print axioms BufferStarvation.CanFund

/-- Actually leaving: Stage 1303 preference to leave, and the
buffer to pay for it. Both legs are needed; neither implies
the other. -/
def ActuallyLeaves (vA vB exitCost buffer : I → ℝ) (i : I) :
    Prop :=
  ExitPrimitive.Leaves vA vB exitCost i ∧
    CanFund exitCost buffer i

#print axioms BufferStarvation.ActuallyLeaves

/-- Buffer-locked: prefers to leave, cannot fund the cost.
Distinct from Stage 1303 `LockedIn`, where staying is
preferred net of cost; here staying is not preferred at all. -/
def BufferLocked (vA vB exitCost buffer : I → ℝ) (i : I) :
    Prop :=
  ExitPrimitive.Leaves vA vB exitCost i ∧
    ¬ CanFund exitCost buffer i

#print axioms BufferStarvation.BufferLocked

/-- **Funding threshold, exact.** Actually leaving is gain
strictly above exit cost and buffer at least exit cost. The
buffer endpoint is included: buffer exactly equal to the cost
funds the exit. -/
theorem actuallyLeaves_iff (vA vB exitCost buffer : I → ℝ)
    (i : I) :
    ActuallyLeaves vA vB exitCost buffer i ↔
      exitCost i < ExitPrimitive.gain vA vB i ∧
        exitCost i ≤ buffer i := by
  unfold ActuallyLeaves CanFund
  rw [(ExitPrimitive.leaves_iff_gain_gt vA vB exitCost i).1]

#print axioms BufferStarvation.actuallyLeaves_iff

/-- **Buffer-locked, exact.** Preference to leave with buffer
strictly below cost: gain above cost, buffer below cost. -/
theorem buffer_locked_iff (vA vB exitCost buffer : I → ℝ)
    (i : I) :
    BufferLocked vA vB exitCost buffer i ↔
      exitCost i < ExitPrimitive.gain vA vB i ∧
        buffer i < exitCost i := by
  unfold BufferLocked CanFund
  rw [(ExitPrimitive.leaves_iff_gain_gt vA vB exitCost i).1]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, lt_of_not_ge h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, not_le_of_gt h2⟩

#print axioms BufferStarvation.buffer_locked_iff

/-- **Monotone in the buffer.** A larger buffer never loses an
exit that a smaller buffer funded: liquidity lock-in is a
threshold, and crossing it is one-directional. -/
theorem actuallyLeaves_mono_buffer (vA vB exitCost buffer buffer' : I → ℝ)
    (i : I) (hbuf : buffer i ≤ buffer' i)
    (h : ActuallyLeaves vA vB exitCost buffer i) :
    ActuallyLeaves vA vB exitCost buffer' i :=
  ⟨h.1, le_trans h.2 hbuf⟩

#print axioms BufferStarvation.actuallyLeaves_mono_buffer

/-- **No schedule pays a cost above the buffer.** Stage 1211
`call_cannot_extract_beyond_liquid` at a one-agent call whose
need is the exit cost and whose liquid wealth is the buffer:
every payment bounded by the buffer falls short of a cost
above it. The funding constraint is not a bargaining position;
no penalty schedule creates the missing cash. -/
theorem exit_payment_cannot_exceed_buffer (exitCost buffer : I → ℝ)
    (i : I) (hbuf : buffer i < exitCost i) :
    ∀ p : Fin 1 → ℝ, (∀ j, p j ≤ buffer i) →
      ∑ j, p j ≠ exitCost i := by
  let c : ComputeLiquidityCapitalCallEquilibrium.CapitalCall
      (Fin 1) :=
    { need := exitCost i
      share := fun _ => 1
      liquid := fun _ => buffer i
      paid := fun _ => min (exitCost i) (buffer i)
      hpaid := fun j => by
        show min (exitCost i) (buffer i)
            ≤ min ((1 : ℝ) * exitCost i) (buffer i)
        rw [one_mul] }
  have hshare : ∑ j, c.share j = 1 := by simp [c]
  have h := (ComputeLiquidityCapitalCallEquilibrium.call_cannot_extract_beyond_liquid
    (ι := Fin 1) c hshare).2.1
  intro p hp
  apply h
  · simp [c]
    exact hbuf
  · intro j
    show p j ≤ c.liquid j
    exact hp j

#print axioms BufferStarvation.exit_payment_cannot_exceed_buffer

/-- **NEGATIVE: wanting is not leaving.** Gain strictly above
cost and buffer strictly below cost: the agent strictly
prefers to leave, does not actually leave, and is not locked
in in Stage 1303's sense — staying is not the preferred
arrangement net of cost, it is the only funded one. Optimality
(1304) and affordability are different constraints, and this
agent binds only on the second. -/
theorem wanting_not_leaving (vA vB exitCost buffer : I → ℝ)
    (i : I) (hgain : exitCost i < ExitPrimitive.gain vA vB i)
    (hbuf : buffer i < exitCost i) :
    ExitPrimitive.Leaves vA vB exitCost i ∧
      ¬ ActuallyLeaves vA vB exitCost buffer i ∧
      ¬ ExitPrimitive.LockedIn vA vB exitCost i ∧
      BufferLocked vA vB exitCost buffer i := by
  have hleaves : ExitPrimitive.Leaves vA vB exitCost i :=
    (ExitPrimitive.leaves_iff_gain_gt vA vB exitCost i).1.mpr hgain
  refine ⟨hleaves, fun h => not_le_of_gt hbuf h.2, fun h => ?_,
    hleaves, not_le_of_gt hbuf⟩
  exact (ExitPrimitive.leaves_iff_gain_gt vA vB exitCost i).2.mp
    hleaves h.2

#print axioms BufferStarvation.wanting_not_leaving

/-- **NEGATIVE: an observed stay is not contentment.** Same
incumbent value `10`, same exit cost `2`, same buffer `1/2`:
against alternative `13` the agent wants to leave and cannot
fund it; against alternative `11` the agent is locked in by
preference. Neither actually leaves. The observed behaviour
is identical and the reasons are opposite, so staying does
not identify satisfaction with the incumbent. -/
theorem observed_stay_not_contentment :
    (∀ i : Fin 1, BufferLocked (fun _ => 10) (fun _ => 13)
      (fun _ => 2) (fun _ => 1 / 2) i ∧
      ¬ ActuallyLeaves (fun _ => 10) (fun _ => 13)
        (fun _ => 2) (fun _ => 1 / 2) i) ∧
    (∀ i : Fin 1, ExitPrimitive.LockedIn (fun _ => 10)
      (fun _ => 11) (fun _ => 2) i ∧
      ¬ ActuallyLeaves (fun _ => 10) (fun _ => 11)
        (fun _ => 2) (fun _ => 1 / 2) i) := by
  constructor <;> intro i
  · rw [buffer_locked_iff]
    unfold ExitPrimitive.gain
    refine ⟨⟨by norm_num, by norm_num⟩, fun h => ?_⟩
    have h2 := h.2
    unfold CanFund at h2
    norm_num at h2
  · constructor
    · rw [ExitPrimitive.lockedIn_iff]
      unfold ExitPrimitive.gain
      constructor <;> norm_num
    · intro h
      have h2 := h.2
      unfold CanFund at h2
      norm_num at h2

#print axioms BufferStarvation.observed_stay_not_contentment

/-- **Zero capital is buffer-locked at every date.** Stage
1129: capital starting at zero stays zero (`no_capital_stays`)
and its share is frozen at zero (`share_frozen`). With the
buffer equal to that capital, any positive exit cost exceeds
the buffer at every date, so a gain above cost still does not
produce an exit: locked in by construction, not by preference
and not by coordination. -/
theorem zero_capital_buffer_locked {α β : ℝ} {Y K : ℕ → ℝ}
    (hK : ∀ t, 0 < K t) (hlaw : ∀ t, K (t + 1) = α * β * Y t)
    (vA vB exitCost : ℕ → ℝ) (t : ℕ)
    (hcost : 0 < exitCost t)
    (hgain : exitCost t < ExitPrimitive.gain vA vB t) :
    WorkerCapital.kpath α β Y K 0 t = 0 ∧
      WorkerCapital.kpath α β Y K 0 t / K t = 0 / K 0 ∧
      BufferLocked vA vB exitCost
        (fun s => WorkerCapital.kpath α β Y K 0 s) t ∧
      ¬ ActuallyLeaves vA vB exitCost
        (fun s => WorkerCapital.kpath α β Y K 0 s) t := by
  have hzero : WorkerCapital.kpath α β Y K 0 t = 0 :=
    WorkerCapital.no_capital_stays (α := α) (β := β) (Y := Y)
      (K := K) hK hlaw t
  have hshare : WorkerCapital.kpath α β Y K 0 t / K t
      = 0 / K 0 :=
    WorkerCapital.share_frozen (α := α) (β := β) (Y := Y)
      (K := K) hK hlaw 0 t
  have hbuf : WorkerCapital.kpath α β Y K 0 t < exitCost t := by
    rw [hzero]; exact hcost
  have hwant := wanting_not_leaving vA vB exitCost
    (fun s => WorkerCapital.kpath α β Y K 0 s) t hgain hbuf
  exact ⟨hzero, hshare, hwant.2.2.2, hwant.2.1⟩

#print axioms BufferStarvation.zero_capital_buffer_locked

/-- **Zero share is buffer-locked on the joined path.** Stage
1260 `zero_absorbing_no_grant`: at full pro rata a zero share
stays zero at every date, so holdings — share times capital —
are zero at every date. With holdings as the buffer, a
positive exit cost and a gain above it still produce no exit.
Saving alone does not fund leaving, for the same reason it
does not create ownership. -/
theorem zero_share_buffer_locked {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I]
    (γi : ℝ) (hγi : 0 ≤ γi) (κ x0 : I → ℝ) (i : I)
    (hi : x0 i = 0) (Kcap : ℝ)
    (vA vB exitCost : I → ℝ)
    (hcost : 0 < exitCost i)
    (hgain : exitCost i < ExitPrimitive.gain vA vB i) :
    (∀ t, ZeroCapitalExit.holdings
        (ConstrainedShares.pathK γi 1 (fun _ => κ) x0 t)
        Kcap i = 0) ∧
      BufferLocked vA vB exitCost
        (fun _ => ZeroCapitalExit.holdings x0 Kcap i) i ∧
      ¬ ActuallyLeaves vA vB exitCost
        (fun _ => ZeroCapitalExit.holdings x0 Kcap i) i := by
  have hpath : ∀ t, ConstrainedShares.pathK γi 1
        (fun _ => κ) x0 t i = 0 :=
    (ZeroCapitalExit.zero_absorbing_no_grant.{_, 0}
      (I := I) γi hγi κ x0 i hi).1
  have hhold : ∀ t, ZeroCapitalExit.holdings
      (ConstrainedShares.pathK γi 1 (fun _ => κ) x0 t)
      Kcap i = 0 := by
    intro t
    unfold ZeroCapitalExit.holdings
    rw [hpath t, zero_mul]
  have hbuf : ZeroCapitalExit.holdings x0 Kcap i
      < exitCost i := by
    unfold ZeroCapitalExit.holdings
    rw [hi, zero_mul]
    exact hcost
  have hwant := wanting_not_leaving vA vB exitCost
    (fun _ => ZeroCapitalExit.holdings x0 Kcap i) i hgain hbuf
  exact ⟨hhold, hwant.2.2.2, hwant.2.1⟩

#print axioms BufferStarvation.zero_share_buffer_locked

/-- **The grant floor funds exit without a prior buffer.**
Stage 1260 `grant_exit_shares`: one grant date (`γi > 0`,
`lam < 1`) puts every share at or above the explicit floor
`(1 - lam) * γi / card I / (1 + γi)`, so holdings at capital
`Kcap > 0` are at least floor times `Kcap`. When that product
covers the exit cost — the floor size needed, stated as the
covering inequality — the exit is funded from the grant
itself, and a gain above cost then actually leaves. This is
the escape route that does not require saving first; its
incidence is dilution of incumbents (Stage 1260
`grant_dilutes_incumbents`), not a free buffer. -/
theorem grant_floor_funds_exit {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I]
    (γi lam : ℝ) (hγi : 0 < γi) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (κ x : I → ℝ) (hκ : ∀ j, 0 < κ j) (hx : ∀ j, 0 ≤ x j)
    (i : I) (Kcap : ℝ) (hKcap : 0 < Kcap)
    (vA vB exitCost : I → ℝ)
    (hcover : exitCost i ≤ (1 - lam) * γi / (Fintype.card I : ℝ)
      / (1 + γi) * Kcap)
    (hgain : exitCost i < ExitPrimitive.gain vA vB i) :
    exitCost i ≤ ZeroCapitalExit.holdings
        (ConstrainedShares.stepK γi lam κ x) Kcap i ∧
      ActuallyLeaves vA vB exitCost
        (fun _ => ZeroCapitalExit.holdings
          (ConstrainedShares.stepK γi lam κ x) Kcap i) i := by
  have hfloor := (ZeroCapitalExit.grant_exit_shares (I := I)
    γi lam hγi hl0 hl1 κ x hκ hx i).1
  have hhold : (1 - lam) * γi / (Fintype.card I : ℝ)
        / (1 + γi) * Kcap
      ≤ ZeroCapitalExit.holdings
          (ConstrainedShares.stepK γi lam κ x) Kcap i := by
    unfold ZeroCapitalExit.holdings
    exact mul_le_mul_of_nonneg_right hfloor hKcap.le
  have hfund : exitCost i ≤ ZeroCapitalExit.holdings
      (ConstrainedShares.stepK γi lam κ x) Kcap i :=
    le_trans hcover hhold
  exact ⟨hfund,
    (ExitPrimitive.leaves_iff_gain_gt vA vB exitCost i).1.mpr
      hgain, hfund⟩

#print axioms BufferStarvation.grant_floor_funds_exit

/-- Shortfall borrowed to fund an exit the buffer cannot:
exit cost minus buffer, positive exactly in the
buffer-locked region. -/
def exitShortfall (exitCost buffer : ℝ) : ℝ :=
  exitCost - buffer

#print axioms BufferStarvation.exitShortfall

/-- Net gain of a debt-financed exit: gain minus cost, minus
the premium on the borrowed shortfall at gross rate `Rd`.
The premium term is the price of converting a liquidity
constraint into a fixed obligation. -/
def debtFinancedNetGain (gain exitCost buffer Rd : ℝ) : ℝ :=
  gain - exitCost - (Rd - 1) * exitShortfall exitCost buffer

#print axioms BufferStarvation.debtFinancedNetGain

/-- **NEGATIVE: credit for exit reintroduces debt.** Buffer
below cost, gross rate above one: the shortfall is positive,
the fixed repayment `Rd * shortfall` strictly exceeds the
amount borrowed, and the premium `(Rd - 1) * shortfall` is
charged against the net gain. At the witness numbers — gain
`3`, cost `2`, buffer `1/2`, gross rate `3` — the agent wants
to leave, the unfunded net gain is `1`, and the debt-financed
net gain is `-2`: borrowing to leave can make leaving worse
than staying. The borrowed exit is interest-bearing debt
(Milestone 8's R1 contract); who bears its loss in bad states
is Stage 1296's incidence question, and it is not assumed
away by calling the loan an exit facility. -/
theorem credit_for_exit_reintroduces_debt
    (exitCost buffer Rd : ℝ) (hbuf : buffer < exitCost)
    (hRd : 1 < Rd) :
    0 < exitShortfall exitCost buffer ∧
    exitShortfall exitCost buffer
      < Rd * exitShortfall exitCost buffer ∧
    0 < (Rd - 1) * exitShortfall exitCost buffer ∧
    debtFinancedNetGain 3 2 (1 / 2) 3 = -2 ∧
    (3 : ℝ) - 2 = 1 := by
  have hshort : 0 < exitShortfall exitCost buffer := by
    unfold exitShortfall; linarith
  refine ⟨hshort, ?_, mul_pos (by linarith) hshort, ?_,
    by norm_num⟩
  · have h : Rd * exitShortfall exitCost buffer
        - exitShortfall exitCost buffer
        = (Rd - 1) * exitShortfall exitCost buffer := by ring
    have hpos : 0 < (Rd - 1) * exitShortfall exitCost buffer :=
      mul_pos (by linarith) hshort
    linarith
  · unfold debtFinancedNetGain exitShortfall
    norm_num

#print axioms BufferStarvation.credit_for_exit_reintroduces_debt

/-- **Non-vacuity witness.** Incumbent `10`, alternative `13`,
gain `3`, exit cost `2`. Buffer `1/2`: wants to leave, cannot
fund it, buffer-locked, does not actually leave. Buffer `2` —
the funding endpoint — actually leaves. Zero-capital worker
at Stage 1260 numbers (`Fin 2`, worker from `![0, 1]`, weights
`![1/2, 5/6]`, capital `10`): holdings zero, buffer-locked
against cost `2` and gain `3`; one grant date at `γi = 1/4`,
`lam = 0` gives holdings exactly `1` (Stage 1260
`zero_exit_witness`), which funds an exit cost of `1` — the
floor at these numbers is `1/10` of capital `10`. Every
hypothesis is discharged with numbers, endpoints included. -/
theorem buffer_starvation_witness :
    (∀ i : Fin 1, ExitPrimitive.gain (fun _ => 10)
      (fun _ => 13) i = 3) ∧
    (∀ i : Fin 1, BufferLocked (fun _ => 10) (fun _ => 13)
      (fun _ => 2) (fun _ => 1 / 2) i) ∧
    (∀ i : Fin 1, ¬ ActuallyLeaves (fun _ => 10) (fun _ => 13)
      (fun _ => 2) (fun _ => 1 / 2) i) ∧
    (∀ i : Fin 1, ActuallyLeaves (fun _ => 10) (fun _ => 13)
      (fun _ => 2) (fun _ => 2) i) ∧
    ZeroCapitalExit.holdings ![0, 1] 10 0 = 0 ∧
    BufferLocked (fun _ => 10) (fun _ => 13) (fun _ => 2)
      (fun _ => ZeroCapitalExit.holdings ![0, 1] 10 0) 0 ∧
    ZeroCapitalExit.holdings
        (ConstrainedShares.stepK (1 / 4) 0 ![1 / 2, 5 / 6]
          ![0, 1]) 10 0 = 1 ∧
    CanFund (fun _ : Fin 2 => 1)
      (fun _ => ZeroCapitalExit.holdings
        (ConstrainedShares.stepK (1 / 4) 0 ![1 / 2, 5 / 6]
          ![0, 1]) 10 0) 0 := by
  have hgrant := ZeroCapitalExit.zero_exit_witness.2.1
  refine ⟨fun i => by unfold ExitPrimitive.gain; norm_num,
    fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_, hgrant, ?_⟩
  · rw [buffer_locked_iff]
    unfold ExitPrimitive.gain
    constructor <;> norm_num
  · intro h
    have h2 := h.2
    unfold CanFund at h2
    norm_num at h2
  · rw [actuallyLeaves_iff]
    unfold ExitPrimitive.gain
    constructor <;> norm_num
  · unfold ZeroCapitalExit.holdings
    norm_num
  · rw [buffer_locked_iff]
    unfold ExitPrimitive.gain ZeroCapitalExit.holdings
    constructor <;> norm_num
  · unfold CanFund
    show (1 : ℝ) ≤ ZeroCapitalExit.holdings
      (ConstrainedShares.stepK (1 / 4) 0 ![1 / 2, 5 / 6]
        ![0, 1]) 10 0
    rw [hgrant]

#print axioms BufferStarvation.buffer_starvation_witness

end BufferStarvation
