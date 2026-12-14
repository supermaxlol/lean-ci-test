/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import LossReserve

/-!
# Protection reserves with exit at net asset value (Stage 1033)

Stage 689 (`Reserves`) carried a protection reserve across dates. Stage 818 (`LossReserve`) derived
the least reserve target from the loss law, and Stage 829 (`ReserveChoice`) showed that a reserve
covers every path only if capacity reaches the largest claim. None of them let holders leave. Here
holders may exit at net asset value (NAV), and the reserve must pay both claims and exits.

**Setting.** Amounts are shares of the fund's assets at the start of a date. A share `ρ` is held
as a liquid reserve, the rest `1 - ρ` in productive assets carried at book value. Claims (losses)
of `ℓ` are paid from the reserve. NAV is then `1 - ℓ`. A share `e` of units exits and is owed
`e (1 - ℓ)` in cash. The date is `Honoured` when the reserve pays the claims and then the exits:
`ℓ ≤ ρ` and `e (1 - ℓ) ≤ ρ - ℓ`.

**One date.**

* `honoured_iff`: the date is honoured exactly when `ρ ≥ e + (1 - e) ℓ`.
* `need_mono`: this need rises in both the exit share and the loss.
* `guarantee`: with exits at most `ē ≤ 1` and losses at most `ℓ̄ ≤ 1`, the reserve share
  `ρ* = ē + (1 - ē) ℓ̄` honours every exit and every loss within the bounds.
* `sharp`: any `ρ < ρ*` fails at `e = ē`, `ℓ = ℓ̄`. So `ρ*` is the least such reserve.
  `rstar_bounds`: `1 - ρ* = (1 - ē)(1 - ℓ̄)`, so `ρ* ∈ [0, 1]`.
* `exit_neutral`: an honoured exit leaves the stayers' value per unit at NAV. Exit moves no value.

**The run when the reserve is short.** Productive assets sold before they pay fetch `φ < 1` per
unit of book value (`fireStay`).

* `run_incentive`: if exits exceed the cash left after claims, honouring them at NAV forces a
  fire sale, and the stayers' value per unit falls strictly below NAV. Exiting at NAV strictly
  beats staying, so every holder prefers to exit first.
* `full_run_fails`: if every holder exits, the fund cannot pay NAV whenever `ρ < 1` and
  `φ < 1`.
* `example_run` (**NEGATIVE**): `ρ = 1/10`, `ℓ̄ = 1/20`, `ē = 1/5`, `φ = 1/2`. Then
  `ρ* = 6/25 > ρ`, the date is not honoured, and stayers get `31/40` per unit against a NAV of
  `19/20`.

**Bridge to Stage 818.** `states_iff`: with losses `ℓ ω ∈ [0, 1]` over finitely many states and
`0 ≤ ē < 1`, every state is honoured exactly when `ρ ≥ ē + (1 - ē) T*`, where `T*` is Stage 818's
least target `tstar ℓ 0` (`LossReserve.full_iff`). At `ē = 0` the bound is Stage 818's target.

**Dynamics.**

* `rebalanced_every_date`: if the reserve is restored to the share `ρ ≥ ρ*` of NAV at the start of
  each date, every date of every path within the bounds is honoured. `nav_closed`: NAV then
  evolves as `V_t = V_0 Π_{i<t} (1 - e_i)(1 - ℓ_i)`.
* `drains`: without restoring, a steady exit share `e ∈ (0, 1]` with no losses and productive
  assets `K > 0` drains the cash. `cash_closed`: `c_t + K = (1 - e)^t (c_0 + K)`. Some date's
  exits then exceed the cash.

Status: **PROVED** for the claims above (the run is a **NEGATIVE** result for reserves below
`ρ*`).

**Not claimed here.** Bounds on exits and losses are given, not derived from holder choice or a
loss law (Stage 818 derives the loss bound). Restoring the reserve between dates assumes that
productive assets convert to cash at book value in normal times. Partial suspension of exits,
gates, and exit fees are not covered. The fire-sale price `φ` is a primitive.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace ReserveExit

/-- Claims and exits are paid from the reserve. -/
def Honoured (ρ ℓ e : ℝ) : Prop := ℓ ≤ ρ ∧ e * (1 - ℓ) ≤ ρ - ℓ

/-- The least reserve share for exits up to `eb` and losses up to `ℓb`. -/
def rstar (eb ℓb : ℝ) : ℝ := eb + (1 - eb) * ℓb

/-- Stayers' value per unit when exits are paid from cash at NAV. -/
def stayValue (ρ ℓ e : ℝ) : ℝ := (ρ - ℓ - e * (1 - ℓ) + (1 - ρ)) / (1 - e)

/-- Stayers' value per unit when the cash shortfall is met by selling book value at `φ`. -/
def fireStay (ρ ℓ e φ : ℝ) : ℝ := (1 - ρ - (e * (1 - ℓ) - (ρ - ℓ)) / φ) / (1 - e)

/-- **The exact condition for one date.** -/
theorem honoured_iff {ρ ℓ e : ℝ} (he : 0 ≤ e) (hℓ : ℓ ≤ 1) :
    Honoured ρ ℓ e ↔ e + (1 - e) * ℓ ≤ ρ := by
  unfold Honoured
  constructor
  · rintro ⟨-, h⟩; nlinarith
  · intro h
    have : 0 ≤ e * (1 - ℓ) := mul_nonneg he (by linarith)
    constructor <;> nlinarith

/-- **The need rises with exits and losses.** -/
theorem need_mono {e ℓ eb ℓb : ℝ} (heeb : e ≤ eb) (hℓℓ : ℓ ≤ ℓb) (heb1 : eb ≤ 1) (hℓb1 : ℓb ≤ 1) :
    e + (1 - e) * ℓ ≤ rstar eb ℓb := by
  unfold rstar
  have h1 : 0 ≤ 1 - eb := by linarith
  have h2 : 0 ≤ 1 - ℓb := by linarith
  have h3 : (1 - eb) * (1 - ℓb) ≤ (1 - e) * (1 - ℓ) :=
    mul_le_mul (by linarith) (by linarith) h2 (by linarith)
  nlinarith

/-- **The reserve `ρ*` honours every exit and loss within the bounds.** -/
theorem guarantee {ρ eb ℓb : ℝ} (heb1 : eb ≤ 1) (hℓb1 : ℓb ≤ 1) (hρ : rstar eb ℓb ≤ ρ) :
    ∀ e ℓ, 0 ≤ e → e ≤ eb → ℓ ≤ ℓb → Honoured ρ ℓ e := fun _ _ he heeb hℓ =>
  (honoured_iff he (hℓ.trans hℓb1)).2 ((need_mono heeb hℓ heb1 hℓb1).trans hρ)

/-- **No smaller reserve does.** -/
theorem sharp {ρ eb ℓb : ℝ} (heb : 0 ≤ eb) (hℓb1 : ℓb ≤ 1) (hρ : ρ < rstar eb ℓb) :
    ¬ Honoured ρ ℓb eb := by
  rw [honoured_iff heb hℓb1]
  unfold rstar at hρ
  linarith

theorem rstar_bounds {eb ℓb : ℝ} (heb0 : 0 ≤ eb) (heb1 : eb ≤ 1) (hℓ0 : 0 ≤ ℓb) (hℓ1 : ℓb ≤ 1) :
    1 - rstar eb ℓb = (1 - eb) * (1 - ℓb) ∧ 0 ≤ rstar eb ℓb ∧ rstar eb ℓb ≤ 1 := by
  unfold rstar
  refine ⟨by ring, by nlinarith, by nlinarith⟩

/-- **Honoured exits are neutral for stayers.** -/
theorem exit_neutral {ρ ℓ e : ℝ} (h : Honoured ρ ℓ e) (he1 : e < 1) :
    0 ≤ ρ - ℓ - e * (1 - ℓ) ∧ stayValue ρ ℓ e = 1 - ℓ := by
  refine ⟨by linarith [h.2], ?_⟩
  unfold stayValue
  have : (1 : ℝ) - e ≠ 0 := by linarith
  field_simp
  ring

/-- **Short reserves give a run incentive.** -/
theorem run_incentive {ρ ℓ e φ : ℝ} (hshort : ρ - ℓ < e * (1 - ℓ))
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (he1 : e < 1) : fireStay ρ ℓ e φ < 1 - ℓ := by
  unfold fireStay
  set sf := e * (1 - ℓ) - (ρ - ℓ) with hsf
  have hsf0 : 0 < sf := by linarith
  have h1 : sf < sf / φ := by
    rw [lt_div_iff₀ hφ0]; nlinarith
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- **A full run cannot be paid at NAV.** -/
theorem full_run_fails {ρ ℓ φ : ℝ} (hρ1 : ρ < 1) (hφ1 : φ < 1) :
    ρ - ℓ + φ * (1 - ρ) < 1 * (1 - ℓ) := by
  nlinarith

/-- **The run example (NEGATIVE).** -/
theorem example_run :
    rstar (1 / 5) (1 / 20) = 6 / 25 ∧ ¬ Honoured (1 / 10) (1 / 20) (1 / 5) ∧
      fireStay (1 / 10) (1 / 20) (1 / 5) (1 / 2) = 31 / 40 ∧ (31 / 40 : ℝ) < 1 - 1 / 20 := by
  refine ⟨by norm_num [rstar], sharp (by norm_num) (by norm_num) (by norm_num [rstar]),
    by norm_num [fireStay], by norm_num⟩

/-! ### Bridge to Stage 818 -/

/-- **Every state honoured iff the reserve meets `eb + (1 - eb) T*`.** -/
theorem states_iff {Ω : Type*} [Fintype Ω] [Nonempty Ω] {L : Ω → ℝ} (hL0 : ∀ ω, 0 ≤ L ω)
    (hL1 : ∀ ω, L ω ≤ 1) {ρ eb : ℝ} (heb0 : 0 ≤ eb) (heb1 : eb < 1) :
    (∀ ω, Honoured ρ (L ω) eb) ↔ eb + (1 - eb) * LossReserve.tstar L 0 ≤ ρ := by
  have hpos : 0 < 1 - eb := by linarith
  have hex : ∀ ω, LossReserve.excess L 0 ω = L ω := fun ω => by
    unfold LossReserve.excess; rw [sub_zero]; exact max_eq_left (hL0 ω)
  have key : ∀ x : ℝ, eb + (1 - eb) * x ≤ ρ ↔ x ≤ (ρ - eb) / (1 - eb) := fun x => by
    rw [le_div_iff₀ hpos]; constructor <;> intro h <;> linarith
  rw [key, ← LossReserve.full_iff]
  refine forall_congr' fun ω => ?_
  rw [honoured_iff heb0 (hL1 ω), key, hex]

/-! ### Dynamics -/

/-- **Restoring the reserve each date honours every date.** -/
theorem rebalanced_every_date {ρ eb ℓb : ℝ} (heb1 : eb ≤ 1) (hℓb1 : ℓb ≤ 1)
    (hρ : rstar eb ℓb ≤ ρ) (e L : ℕ → ℝ) (he0 : ∀ t, 0 ≤ e t) (heeb : ∀ t, e t ≤ eb)
    (hL : ∀ t, L t ≤ ℓb) : ∀ t, Honoured ρ (L t) (e t) := fun t =>
  guarantee heb1 hℓb1 hρ (e t) (L t) (he0 t) (heeb t) (hL t)

/-- NAV along a path: losses then exits each date. -/
def navPath (V0 : ℝ) (e L : ℕ → ℝ) : ℕ → ℝ
  | 0 => V0
  | t + 1 => (1 - e t) * (1 - L t) * navPath V0 e L t

theorem nav_closed (V0 : ℝ) (e L : ℕ → ℝ) (t : ℕ) :
    navPath V0 e L t = V0 * ∏ i ∈ range t, ((1 - e i) * (1 - L i)) := by
  induction t with
  | zero => simp [navPath]
  | succ t ih => rw [navPath, ih, prod_range_succ]; ring

/-- Cash with no restoring, no losses, a steady exit share `e` and productive assets `K`. -/
def cashPath (c0 K e : ℝ) : ℕ → ℝ
  | 0 => c0
  | t + 1 => cashPath c0 K e t - e * (cashPath c0 K e t + K)

theorem cash_closed (c0 K e : ℝ) (t : ℕ) : cashPath c0 K e t + K = (1 - e) ^ t * (c0 + K) := by
  induction t with
  | zero => simp [cashPath]
  | succ t ih =>
    rw [cashPath, pow_succ]
    have : cashPath c0 K e t - e * (cashPath c0 K e t + K) + K =
        (1 - e) * (cashPath c0 K e t + K) := by ring
    rw [this, ih]; ring

/-- **Without restoring, steady exits drain the cash.** -/
theorem drains {c0 K e : ℝ} (hK : 0 < K) (he0 : 0 < e) (he1 : e ≤ 1) (hA : 0 < c0 + K) :
    ∃ t, cashPath c0 K e t < e * (cashPath c0 K e t + K) := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hK hA) (show 1 - e < 1 by linarith)
  refine ⟨n, ?_⟩
  have hc := cash_closed c0 K e n
  have hp : 0 ≤ (1 - e) ^ n := pow_nonneg (by linarith) n
  have hlt : (1 - e) ^ n * (c0 + K) < K := by rwa [lt_div_iff₀ hA] at hn
  have h2 : (1 - e) * ((1 - e) ^ n * (c0 + K)) ≤ (1 - e) ^ n * (c0 + K) := by
    have : 0 ≤ (1 - e) ^ n * (c0 + K) := mul_nonneg hp hA.le
    nlinarith
  nlinarith

end ReserveExit

end

#print axioms ReserveExit.honoured_iff
#print axioms ReserveExit.need_mono
#print axioms ReserveExit.guarantee
#print axioms ReserveExit.sharp
#print axioms ReserveExit.rstar_bounds
#print axioms ReserveExit.exit_neutral
#print axioms ReserveExit.run_incentive
#print axioms ReserveExit.full_run_fails
#print axioms ReserveExit.example_run
#print axioms ReserveExit.states_iff
#print axioms ReserveExit.rebalanced_every_date
#print axioms ReserveExit.nav_closed
#print axioms ReserveExit.cash_closed
#print axioms ReserveExit.drains
