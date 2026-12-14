import Mathlib

/-! Stage 812 : the retention rule that keeps productive capacity against obsolescence, and the debt spiral.

A productive asset of value `K t` yields cash `y K t` per period (`y > 0`) and loses a share `δ t ∈ [0, δ̄]` of its
value to obsolescence and wear (any path below the bound `δ̄ < 1`).

* Ownership fund: it retains a share `r ∈ [0, 1]` of the cash flow for replacement and pays out the rest,
  `(1 − r) y K t`: `K (t+1) = (1 − δ t + r y) K t`.
* Debt: it owes a fixed service `D > 0` per period and reinvests what is left,
  `K (t+1) = (1 − δ t) K t + (y K t − D)` (a negative remainder is met by selling capacity).

(i)   `own_floor`, `own_mono`: if `r y ≥ δ̄`, capacity never falls, along every depreciation path below `δ̄`.
(ii)  `own_sharp`: if `r y < δ̄` and depreciation stays at `δ̄`, capacity falls strictly every period: `r* = δ̄ / y`
      is the least retention that protects capacity.
(iii) `rstar_feasible`, `payout_at_rstar`: `r* ≤ 1` exactly when `δ̄ ≤ y`, and then the sustainable payout is
      `(y − δ̄) K`.
(iv)  `jump_covered`: a liquid buffer of a share `b ≥ j` of capacity covers a sudden one-off loss of a share `j`.
(v)   `debt_spiral`, `debt_exhausts`: under debt, if the net yield cannot cover the service at the start,
      `(y − δ̄) K 0 < D` with `δ̄ ≤ y`, then at depreciation `δ̄` capacity falls every period, the shortfall widens, and
      capacity is exhausted (`K t < 0`) at a finite date. The ownership fund with `r ≥ r*` never reaches that point,
      because its payout is a share of cash flow, not a fixed amount.

Sharp: yield per unit of value is constant (falling compute prices would lower `y`; then `r*` rises with it);
obsolescence is a bound, not a distribution. -/
noncomputable section

namespace ObsolescenceReserve

def Kown (y r : ℝ) (δ : ℕ → ℝ) (K0 : ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => (1 - δ t + r * y) * Kown y r δ K0 t

def Kdebt (y D : ℝ) (δ : ℕ → ℝ) (K0 : ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => (1 - δ t) * Kdebt y D δ K0 t + (y * Kdebt y D δ K0 t - D)

theorem own_mono {y r δb K0 : ℝ} {δ : ℕ → ℝ} (hK0 : 0 ≤ K0) (hδ : ∀ t, δ t ≤ δb) (hr : δb ≤ r * y) :
    ∀ t, 0 ≤ Kown y r δ K0 t ∧ Kown y r δ K0 t ≤ Kown y r δ K0 (t + 1)
  | 0 => by
    refine ⟨hK0, ?_⟩
    simp only [Kown]
    nlinarith [hδ 0]
  | t + 1 => by
    obtain ⟨h0, h1⟩ := own_mono hK0 hδ hr t
    have hn : 0 ≤ Kown y r δ K0 (t + 1) := le_trans h0 h1
    refine ⟨hn, ?_⟩
    show Kown y r δ K0 (t + 1) ≤ (1 - δ (t + 1) + r * y) * Kown y r δ K0 (t + 1)
    nlinarith [hδ (t + 1)]

theorem own_floor {y r δb K0 : ℝ} {δ : ℕ → ℝ} (hK0 : 0 ≤ K0) (hδ : ∀ t, δ t ≤ δb) (hr : δb ≤ r * y) :
    ∀ t, K0 ≤ Kown y r δ K0 t
  | 0 => le_rfl
  | t + 1 => le_trans (own_floor hK0 hδ hr t) (own_mono hK0 hδ hr t).2

theorem own_sharp {y r δb K0 : ℝ} (hK0 : 0 < K0) (hδb : δb < 1) (hr0 : 0 ≤ r * y) (hr : r * y < δb) :
    ∀ t, 0 < Kown y r (fun _ => δb) K0 t ∧ Kown y r (fun _ => δb) K0 (t + 1) < Kown y r (fun _ => δb) K0 t
  | 0 => by
    refine ⟨hK0, ?_⟩
    show (1 - δb + r * y) * K0 < K0
    nlinarith
  | t + 1 => by
    obtain ⟨h0, h1⟩ := own_sharp hK0 hδb hr0 hr t
    have hp : 0 < Kown y r (fun _ => δb) K0 (t + 1) := by
      show 0 < (1 - δb + r * y) * Kown y r (fun _ => δb) K0 t
      exact mul_pos (by linarith) h0
    refine ⟨hp, ?_⟩
    show (1 - δb + r * y) * Kown y r (fun _ => δb) K0 (t + 1) < Kown y r (fun _ => δb) K0 (t + 1)
    nlinarith

theorem rstar_feasible {y δb : ℝ} (hy : 0 < y) : δb / y ≤ 1 ↔ δb ≤ y := div_le_one hy

theorem rstar_protects {y δb : ℝ} (hy : 0 < y) : δb ≤ (δb / y) * y := by
  rw [div_mul_cancel₀ δb hy.ne']

theorem payout_at_rstar {y δb K : ℝ} (hy : 0 < y) : (1 - δb / y) * y * K = (y - δb) * K := by
  field_simp

theorem jump_covered {j b K : ℝ} (hK : 0 ≤ K) (hjb : j ≤ b) : K ≤ (1 - j) * K + b * K := by nlinarith

theorem debt_spiral {y D δb K0 : ℝ} (hyδ : δb ≤ y) (hgap : (y - δb) * K0 < D) :
    ∀ t, (y - δb) * Kdebt y D (fun _ => δb) K0 t < D ∧
      Kdebt y D (fun _ => δb) K0 (t + 1) ≤ Kdebt y D (fun _ => δb) K0 t - (D - (y - δb) * K0)
  | 0 => by
    refine ⟨hgap, ?_⟩
    show (1 - δb) * K0 + (y * K0 - D) ≤ K0 - (D - (y - δb) * K0)
    nlinarith
  | t + 1 => by
    obtain ⟨h0, h1⟩ := debt_spiral hyδ hgap t
    have hK : Kdebt y D (fun _ => δb) K0 (t + 1) ≤ Kdebt y D (fun _ => δb) K0 t := by linarith
    have hm : (y - δb) * Kdebt y D (fun _ => δb) K0 (t + 1) ≤ (y - δb) * Kdebt y D (fun _ => δb) K0 t :=
      mul_le_mul_of_nonneg_left hK (by linarith)
    have hmono : ∀ s, Kdebt y D (fun _ => δb) K0 s ≤ K0 := by
      intro s
      induction s with
      | zero => exact le_rfl
      | succ s ih =>
        show (1 - δb) * Kdebt y D (fun _ => δb) K0 s + (y * Kdebt y D (fun _ => δb) K0 s - D) ≤ K0
        nlinarith [mul_le_mul_of_nonneg_left ih (by linarith : (0:ℝ) ≤ y - δb)]
    refine ⟨by linarith, ?_⟩
    show (1 - δb) * Kdebt y D (fun _ => δb) K0 (t + 1) + (y * Kdebt y D (fun _ => δb) K0 (t + 1) - D) ≤
      Kdebt y D (fun _ => δb) K0 (t + 1) - (D - (y - δb) * K0)
    nlinarith [mul_le_mul_of_nonneg_left (hmono (t + 1)) (by linarith : (0:ℝ) ≤ y - δb)]

theorem debt_exhausts {y D δb K0 : ℝ} (hyδ : δb ≤ y) (hgap : (y - δb) * K0 < D) :
    ∃ t, Kdebt y D (fun _ => δb) K0 t < 0 := by
  set g := D - (y - δb) * K0 with hg
  have hgpos : 0 < g := by linarith
  have hlin : ∀ t : ℕ, Kdebt y D (fun _ => δb) K0 t ≤ K0 - t * g := by
    intro t
    induction t with
    | zero => simp [Kdebt]
    | succ t ih =>
      have := (debt_spiral hyδ hgap t).2
      push_cast
      linarith [add_mul (t : ℝ) 1 g]
  obtain ⟨n, hn⟩ := exists_nat_gt (K0 / g)
  refine ⟨n, lt_of_le_of_lt (hlin n) ?_⟩
  rw [div_lt_iff₀ hgpos] at hn
  linarith

#print axioms ObsolescenceReserve.own_mono
#print axioms ObsolescenceReserve.own_floor
#print axioms ObsolescenceReserve.own_sharp
#print axioms ObsolescenceReserve.rstar_feasible
#print axioms ObsolescenceReserve.rstar_protects
#print axioms ObsolescenceReserve.payout_at_rstar
#print axioms ObsolescenceReserve.jump_covered
#print axioms ObsolescenceReserve.debt_spiral
#print axioms ObsolescenceReserve.debt_exhausts

end ObsolescenceReserve
