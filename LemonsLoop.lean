import InstalledCapital
import Lemons

/-! Stage 760 (draft): lemons inside the installed-capital loop (716's open item; CLOSE_PLAN_2 T8).

At every date `t` the installed units carry qualities `v t k` known only to their holders and weights `w t k > 0`
(units held). Buyers value quality at `g t ≥ 0` per unit; sellers receive `(1 − f t) p` (710's friction).

(i)   `no_trade`: if `g (1 − f) ≤ 1`, every pooling resale outcome with a positive price sells nothing (`A = ∅`).
      This sharpens 716 `unravel` from `g ≤ 1, f ≥ 0` to the exact condition `g (1 − f) ≤ 1`.
(ii)  `lemons_loop`: if `g t (1 − f t) ≤ 1` at every date, then at every date no installed unit is resold at a positive
      pooling price, and the installed-capital loop is 678's no-resale loop: for every sequence of realised states
      there is exactly one path of savings and installed holdings (`InstalledCapital.lpath_exists_unique`).

So hidden quality without enough gains from trade does not break the loop; it removes the resale market and the
loop is the one already proved. Not claimed: the case `g (1 − f) > 1` (a pooling price may or may not exist; the
loop with active lemons resale is OPEN); separating mechanisms; qualities that change with use.
Status: PROVED (REPL-clean 2026-12-02). -/
noncomputable section
open scoped BigOperators
open Finset

namespace LemonsLoop
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle InstalledCapital

variable {ι : Type*}

/-- (i) With `g (1 − f) ≤ 1`, no units are sold at any positive pooling price. -/
theorem no_trade {A : Finset ι} {w v : ι → ℝ} (hw : ∀ k ∈ A, 0 < w k)
    {p f g : ℝ} (hp : 0 < p) (hg0 : 0 ≤ g) (hgf : g * (1 - f) ≤ 1)
    (hsell : ∀ k ∈ A, v k < (1 - f) * p)
    (hprice : p * ∑ k ∈ A, w k = g * ∑ k ∈ A, w k * v k) : A = ∅ := by
  by_contra hne
  have hA : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  have := Lemons.trade_needs_gains hA hw hp hg0 hsell hprice
  linarith

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- (ii) Lemons inside the loop: no resale at any date, and the loop is 678's unique no-resale path. -/
theorem lemons_loop [Nonempty Hh] {E : (J → ℝ) → Economy Sx J Hh} {d : J → ℝ}
    (hd1 : ∀ j, d j ≤ 1)
    (hinj : ∀ X, ∀ z w : J → ℝ, (∀ s, W (E X).R z s = W (E X).R w s) → z = w)
    {p0 : (Hh → ℝ) × (Hh → J → ℝ)} (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j)
    (ω : ℕ → Sx) {f g : ℕ → ℝ} (hg0 : ∀ t, 0 ≤ g t) (hgf : ∀ t, g t * (1 - f t) ≤ 1) :
    (∀ t (A : Finset ι) (w v : ι → ℝ) (p : ℝ), (∀ k ∈ A, 0 < w k) → 0 < p →
        (∀ k ∈ A, v k < (1 - f t) * p) → p * ∑ k ∈ A, w k = g t * ∑ k ∈ A, w k * v k → A = ∅) ∧
    ∃ P : ℕ → (Hh → ℝ) × (Hh → J → ℝ), (P 0 = p0 ∧ ∀ t, LStep E d (P t) (ω t) (P (t + 1))) ∧
      (∀ t, (∀ h, 0 < (P t).1 h) ∧ ∀ h j, 0 ≤ (P t).2 h j) ∧
      ∀ Q : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Q 0 = p0 ∧ ∀ t, LStep E d (Q t) (ω t) (Q (t + 1))) → Q = P :=
  ⟨fun t _ _ _ _ hw hp hs hpr => no_trade hw hp (hg0 t) (hgf t) hs hpr,
    lpath_exists_unique hd1 hinj hp0 ω⟩

/-- `g (1 − f) ≤ 1` is exact: with `g (1 − f) > 1` a single unit of quality `v > 0` trades at `p = g v`. -/
theorem one_unit_trades {v f g : ℝ} (hv : 0 < v) (hg : 0 < g) (hgf : 1 < g * (1 - f)) :
    0 < g * v ∧ v < (1 - f) * (g * v) ∧ (g * v) * 1 = g * (1 * v) := by
  refine ⟨mul_pos hg hv, ?_, by ring⟩
  have : 1 * v < (g * (1 - f)) * v := mul_lt_mul_of_pos_right hgf hv
  nlinarith

end LemonsLoop

end

#print axioms LemonsLoop.no_trade
#print axioms LemonsLoop.lemons_loop
#print axioms LemonsLoop.one_unit_trades
