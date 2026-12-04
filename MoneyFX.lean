import DynamicEconomy

/-! Stage 844: money and nominal exchange rates.

Stages 839/840 determine relative prices of goods; the real exchange rate is a relative price of goods. Here money is
added in two ways.

(a) **Unbacked money in a finite horizon.** A household at date `t` holds money `m0`, faces goods prices `p` and a
    money price `q > 0`, chooses goods `x ≥ 0` and money to carry `m ≥ 0` subject to
    `p·x + q m ≤ w + q m0`, and values `U x + V (q' m)`, where `q'` is what money will buy at the next date and `V`
    is any valuation of that. `no_hold`: if money will buy nothing next date (`q' = 0`) and `U` strictly increases in
    some good with a positive price, the household carries no money. `fiat_worthless`: if the stock of money `M > 0`
    must be held at every date when its price is positive, and money buys nothing after the last date `T`, then its
    price is zero at every date (backward induction). Unbacked money has no value in a finite horizon.

(b) **Cash in advance and nominal exchange rates.** Currency area `c` at date `d` has money stock `M c d > 0`; the
    goods traded there have real value `V c d > 0` at the equilibrium prices of 839/840; trades must be paid in local
    money, so the nominal price level `P c d` solves `P · V = M`. `price_level`: `P = M/V` is the unique solution.
    `nominal_fx`: the law of one price for a traded good with a positive real price gives the unique nominal exchange
    rate `e = P_H/P_F = (M_H/M_F)(V_F/V_H)`. `neutral`: scaling a money stock by `λ > 0` scales the price level and the
    exchange rate by `λ` and changes no real quantity or relative price (these are fixed by 839/840 before money).

Not claimed: a positive value of unbacked money in an infinite horizon; why trades must be paid in money (the
cash-in-advance constraint is supplied); interest on money (there is none here).
-/

noncomputable section
open scoped BigOperators
open Finset MaximumTheorem

namespace MoneyFX

section Fiat
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A household's date problem with money. -/
def feas (p : S → ℝ) (q w m0 : ℝ) (z : (S → ℝ) × ℝ) : Prop :=
  (∀ s, 0 ≤ z.1 s) ∧ 0 ≤ z.2 ∧ val p z.1 + q * z.2 ≤ w + q * m0

/-- **No one carries money that will buy nothing.** -/
theorem no_hold {p : S → ℝ} {q q' w m0 : ℝ} {U : (S → ℝ) → ℝ} {V : ℝ → ℝ} {g : S}
    (hq : 0 < q) (hq' : q' = 0) (hpg : 0 < p g)
    (hmono : ∀ x : S → ℝ, ∀ c : ℝ, 0 < c → U x < U (x + c • Pi.single g 1))
    {z : (S → ℝ) × ℝ} (hz : feas p q w m0 z)
    (hopt : ∀ z', feas p q w m0 z' → U z'.1 + V (q' * z'.2) ≤ U z.1 + V (q' * z.2)) : z.2 = 0 := by
  by_contra hne
  have hm : 0 < z.2 := lt_of_le_of_ne hz.2.1 (Ne.symm hne)
  set c := q * z.2 / p g with hc
  have hc0 : 0 < c := div_pos (mul_pos hq hm) hpg
  have hf : feas p q w m0 (z.1 + c • Pi.single g 1, 0) := by
    refine ⟨fun s => ?_, le_rfl, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> nlinarith [hz.1 s]
    · show val p (z.1 + c • Pi.single g 1) + q * 0 ≤ w + q * m0
      rw [DynamicEconomy.val_add, DynamicEconomy.val_smul, DynamicEconomy.val_single, hc,
        div_mul_cancel₀ _ hpg.ne']
      linarith [hz.2.2]
  have h := hopt _ hf
  simp only [hq', zero_mul] at h
  have := hmono z.1 c hc0
  linarith

/-- **Unbacked money is worthless in a finite horizon.** -/
theorem fiat_worthless (q : ℕ → ℝ) (hq : ∀ t, 0 ≤ q t) (T : ℕ) (hT : q (T + 1) = 0)
    (hstep : ∀ t, q (t + 1) = 0 → 0 < q t → False) : ∀ t, t ≤ T + 1 → q t = 0 := by
  have key : ∀ n, n ≤ T + 1 → q (T + 1 - n) = 0 := by
    intro n
    induction n with
    | zero => intro _; simpa using hT
    | succ n ih =>
      intro hn
      have h1 : T + 1 - n = (T + 1 - (n + 1)) + 1 := by omega
      have hprev := ih (by omega)
      rw [h1] at hprev
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd hlt (not_lt.2 (hq _))
      · exact hstep _ hprev hgt
  intro t ht
  have := key (T + 1 - t) (by omega)
  rwa [show T + 1 - (T + 1 - t) = t by omega] at this

/-- The market step: if every household carries no money whenever money will buy nothing next date, and the stock
`M > 0` must be held whenever money has a positive price, then a positive price is impossible. -/
theorem step_of_households {H : Type*} [Fintype H] {M : ℝ} (hM : 0 < M) {m : H → ℝ}
    (hclear : ∑ h, m h = M) (hzero : ∀ h, m h = 0) : False := by
  simp [hzero] at hclear
  linarith

end Fiat

section FX

/-- **The price level is determined.** -/
theorem price_level {M V P : ℝ} (hV : 0 < V) : P * V = M ↔ P = M / V := by
  constructor
  · intro h; rw [← h]; field_simp
  · intro h; rw [h]; field_simp

/-- **The nominal exchange rate is determined.** With the law of one price for a good of positive real price,
`e · P_F · p = P_H · p`, the rate is unique and equals `(M_H/M_F)(V_F/V_H)`. -/
theorem nominal_fx {MH MF VH VF PH PF e pg : ℝ} (hMF : 0 < MF) (hVH : 0 < VH) (hVF : 0 < VF) (hpg : 0 < pg)
    (hH : PH * VH = MH) (hF : PF * VF = MF) (hlop : e * PF * pg = PH * pg) :
    e = PH / PF ∧ e = (MH / MF) * (VF / VH) := by
  have hPF : 0 < PF := by
    have : PF = MF / VF := (price_level hVF).1 hF
    rw [this]; exact div_pos hMF hVF
  have he : e = PH / PF := by
    have : e * PF = PH := by
      have := mul_right_cancel₀ hpg.ne' hlop; linarith
    field_simp; linarith
  refine ⟨he, ?_⟩
  rw [he, (price_level hVH).1 hH, (price_level hVF).1 hF]
  field_simp

/-- **Money is neutral.** Scaling the home money stock by `λ` scales the home price level and the exchange rate by
`λ`; real values `V` (and every real quantity and relative price behind them) are unchanged. -/
theorem neutral {MH MF VH VF lam : ℝ} (hVH : 0 < VH) (hVF : 0 < VF) (hMF : 0 < MF) :
    (lam * MH) / VH = lam * (MH / VH) ∧
      ((lam * MH) / VH) / (MF / VF) = lam * ((MH / VH) / (MF / VF)) := by
  constructor <;> field_simp

end FX

end MoneyFX

#print axioms MoneyFX.no_hold
#print axioms MoneyFX.fiat_worthless
#print axioms MoneyFX.step_of_households
#print axioms MoneyFX.price_level
#print axioms MoneyFX.nominal_fx
#print axioms MoneyFX.neutral
