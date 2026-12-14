import FairShares

/-! Stage 803 (draft): the production tranche acquired by contract.

788 gives the fund a tranche `g` of each issue as a rule. Here the fund BUYS it: it pays a price `P` once, out of
its balance, and the inflow rises by the tranche's dividend `d ≥ 0` per date from then on. The seller (the
enterprise's owners) accepts any `P ≥ v_s`, its own value of what it gives up. With `I` the inflow before, `ρ`, `κ`
as in 801, and reserve target `T`:

(i)   `path_between`: a fund path always lies between its start and its steady fund (the gap of 801 (ii) shrinks
      geometrically and never changes sign).
(ii)  `reserve_safe`: buying at `P` never takes the fund below `T`, at any date, when `P ≤ B₀ − T` and the new
      steady fund `(I + d) / q` is at least `T`.
(iii) `reserve_sharp`: both conditions are needed. `P > B₀ − T` breaches at once; a new steady fund below `T`
      breaches at some date.
(iv)  `receipts_gain`: in the steady state the members together receive `d` more per date (801/802 pass-through).
(v)   `payback`: without interest, the members' cumulative gain `N d` covers the price exactly when `N d ≥ P`.
(vi)  `trade_exists`: a price acceptable to the seller and safe for the reserve exists exactly when
      `v_s ≤ B₀ − T` (given the new steady fund meets `T`); the acceptable prices are `[v_s, B₀ − T]`.

Sharp: `d` is the tranche's dividend per date in the steady state, taken as given (its dependence on production
risk is 804); the seller's value `v_s` is a primitive. No claim that the trade is efficient beyond the stated
criterion. -/
noncomputable section

namespace TrancheContract
open SustainablePayout

variable {κ I ρ : ℝ}

/-- (i) The path lies between its start and its steady fund. -/
theorem path_between (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (B₀ : ℝ) (n : ℕ) :
    min B₀ (fund κ I ρ) ≤ path κ I ρ B₀ n ∧ path κ I ρ B₀ n ≤ max B₀ (fund κ I ρ) := by
  have hg := path_gap (I := I) hκ0 hκ1 hρ0 B₀ n
  have hc0 : 0 ≤ (1 - ρ) * (1 - κ) := mul_nonneg (by linarith) (by linarith)
  have hc1 : (1 - ρ) * (1 - κ) ≤ 1 := by rw [keep_eq]; linarith [den_pos hκ0 hκ1 hρ0]
  have hp0 : 0 ≤ ((1 - ρ) * (1 - κ)) ^ n := pow_nonneg hc0 n
  have hp1 : ((1 - ρ) * (1 - κ)) ^ n ≤ 1 := pow_le_one₀ hc0 hc1
  set F := fund κ I ρ
  set a := ((1 - ρ) * (1 - κ)) ^ n
  rcases le_total B₀ F with h | h
  · rw [min_eq_left h, max_eq_right h]
    have h1 : a * (B₀ - F) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0 (by linarith)
    have h2 : B₀ - F ≤ a * (B₀ - F) := by nlinarith
    constructor <;> linarith
  · rw [min_eq_right h, max_eq_left h]
    have h1 : 0 ≤ a * (B₀ - F) := mul_nonneg hp0 (by linarith)
    have h2 : a * (B₀ - F) ≤ B₀ - F := by nlinarith
    constructor <;> linarith

/-- (ii) A purchase within the slack never breaches the reserve target. -/
theorem reserve_safe (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {d B₀ P T : ℝ}
    (hP : P ≤ B₀ - T) (hF : T ≤ fund κ (I + d) ρ) (n : ℕ) : T ≤ path κ (I + d) ρ (B₀ - P) n :=
  (le_min (by linarith) hF).trans (path_between hκ0 hκ1 hρ0 hρ1 (B₀ - P) n).1

/-- (iii) Both conditions are needed. -/
theorem reserve_sharp (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {d B₀ P T : ℝ} :
    (B₀ - T < P → path κ (I + d) ρ (B₀ - P) 0 < T) ∧
    (fund κ (I + d) ρ < T → ∃ n, path κ (I + d) ρ (B₀ - P) n < T) := by
  refine ⟨fun h => by simp only [path]; linarith, fun h => ?_⟩
  have := (path_tendsto (I := I + d) hκ0 hκ1 hρ0 hρ1 (B₀ - P)).eventually (gt_mem_nhds h)
  exact this.exists

/-- (iv) Steady receipts rise by the dividend. -/
theorem receipts_gain {H : Type*} [Fintype H] {ω θ : H → ℝ} (hω : ∑ h, ω h = 1) (hθ : ∑ h, θ h = 1)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ : 0 ≤ ρ) (d : ℝ) :
    ∑ h, FairShares.recv ω θ κ ρ (fund κ (I + d) ρ) h - ∑ h, FairShares.recv ω θ κ ρ (fund κ I ρ) h = d := by
  rw [FairShares.pass_through hω hθ hκ0 hκ1 hρ, FairShares.pass_through hω hθ hκ0 hκ1 hρ]
  ring

/-- (v) Interest-free payback. -/
theorem payback {d P : ℝ} (hd : 0 < d) (N : ℕ) : P ≤ N * d ↔ P / d ≤ N := (div_le_iff₀ hd).symm

/-- (vi) An acceptable, reserve-safe price exists exactly when `v_s ≤ B₀ − T`. -/
theorem trade_exists (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {d B₀ T v : ℝ}
    (hF : T ≤ fund κ (I + d) ρ) :
    (∃ P, v ≤ P ∧ ∀ n, T ≤ path κ (I + d) ρ (B₀ - P) n) ↔ v ≤ B₀ - T := by
  constructor
  · rintro ⟨P, hvP, hall⟩
    by_contra hlt
    push Not at hlt
    have := (reserve_sharp (I := I) (d := d) (B₀ := B₀) (P := P) (T := T) hκ0 hκ1 hρ0 hρ1).1 (by linarith)
    linarith [hall 0]
  · intro h
    exact ⟨v, le_rfl, reserve_safe hκ0 hκ1 hρ0 hρ1 h hF⟩

#print axioms TrancheContract.path_between
#print axioms TrancheContract.reserve_safe
#print axioms TrancheContract.reserve_sharp
#print axioms TrancheContract.receipts_gain
#print axioms TrancheContract.payback
#print axioms TrancheContract.trade_exists

end TrancheContract
