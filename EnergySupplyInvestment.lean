/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeDemandClearing

/-!
# Energy supply chosen by producers (Stage 1134)

Stage 1133 set the price of compute with the price of energy given. Here energy producers
choose generation capacity and the energy price follows.

Setting: a unit of compute needs `e > 0` units of energy, a unit of hardware held at cost `u`,
and other inputs costing `v`. Buyers spend `M > 0` on compute. A unit of generation capacity
costs `qE`, wears at `δE` and needs maintenance `m` per period, so it is held at
`uE = qE (δE + ρ) + m`. Fuel costs `f` per unit of energy. Energy demand comes from compute:
at energy price `pE` it is `e M / (u + e pE + v)`.

* `long_run_general`: with constant returns and any positive demand, a market clears with
  profit-maximising producers exactly at price = unit cost and quantity = demand there.
* `two_markets`: energy and compute both clear exactly when `pE = uE + f`,
  `p = u + e pE + v`, `Q = M / p` and energy used is `e Q`. Both prices are derived.
* `energy_owners_earn_patience`: owners of generation earn exactly `ρ` on it.
* `energy_scarce`: with generation fixed at `G` and `e M > (u + v + e f) G`, the energy market
  clears at `pE = M / G - (u + v) / e > f` with all capacity used. Compute output is `G / e`.
* `generation_pays_iff`: generation capacity is then worth adding exactly when
  `M / G - (u + v) / e - f > uE`.
* `extra_hardware_idle` (NEGATIVE): when energy binds, hardware beyond `G / e` adds no output and
  strictly lowers owners' value when it costs anything (Stage 1125). Investing in an input that
  does not bind has no return.

**Built on.** Stage 1133 (`LongRunEq`, `long_run_iff`, `owners_earn_patience`), Stage 1125
(`value`, `hardware_optimal`), Stage 1126 (`cashFlow`, `owner_return`), Stage 1073 (replacement
inside the holding cost).

**Status: PARTIAL.** Energy and compute prices are derived. Cooling and network are still
priced as given inputs in `v` (Stage 1135). One fuel price, one technology.

**Not claimed.** Any number about real power systems.
-/

namespace EnergySupplyInvestment

/-- Clearing with profit-maximising producers facing demand `D`. -/
def LongRunEqD (c : ℝ) (D : ℝ → ℝ) (p Q : ℝ) : Prop :=
  0 < p ∧ 0 ≤ Q ∧ (∀ Q', 0 ≤ Q' → (p - c) * Q' ≤ (p - c) * Q) ∧ Q = D p

/-- **Price is unit cost, quantity is demand there.** -/
theorem long_run_general {c : ℝ} {D : ℝ → ℝ} (hc : 0 < c) (hD : ∀ p, 0 < p → 0 < D p)
    {p Q : ℝ} : LongRunEqD c D p Q ↔ p = c ∧ Q = D c := by
  constructor
  · rintro ⟨hp, hQ, hmax, hd⟩
    have hpc : p = c := by
      rcases lt_trichotomy p c with h | h | h
      · have hQp : 0 < Q := hd ▸ hD p hp
        have := hmax 0 le_rfl
        nlinarith
      · exact h
      · have := hmax (Q + 1) (by linarith)
        nlinarith
    exact ⟨hpc, by rw [hd, hpc]⟩
  · rintro ⟨hp, hQ⟩
    subst hp
    exact ⟨hc, hQ ▸ (hD p hc).le, fun Q' _ => by simp, hQ⟩

/-- Energy demand derived from compute. -/
noncomputable def energyDemand (e M u v : ℝ) (pE : ℝ) : ℝ := e * M / (u + e * pE + v)

/-- **Energy and compute both clear.** -/
theorem two_markets {e M u v uE f pE E p Q : ℝ} (he : 0 < e) (hM : 0 < M) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hc : 0 < uE + f) :
    (LongRunEqD (uE + f) (energyDemand e M u v) pE E ∧
      ComputeDemandClearing.LongRunEq (u + e * pE + v) M p Q) ↔
      pE = uE + f ∧ p = u + e * pE + v ∧ Q = M / p ∧ E = e * Q := by
  have hD : ∀ x, 0 < x → 0 < energyDemand e M u v x := fun x hx => by
    unfold energyDemand; have := mul_pos he hx; positivity
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨hpE, hE⟩ := (long_run_general hc hD).1 h1
    have hcpos : 0 < u + e * pE + v := by rw [hpE]; nlinarith
    obtain ⟨hp, hQ⟩ := (ComputeDemandClearing.long_run_iff hcpos hM).1 h2
    refine ⟨hpE, hp, by rw [hQ, hp], ?_⟩
    rw [hE, hQ, ← hpE]; unfold energyDemand; ring
  · rintro ⟨hpE, hp, hQ, hE⟩
    have hcpos : 0 < u + e * pE + v := by rw [hpE]; nlinarith
    refine ⟨(long_run_general hc hD).2 ⟨hpE, ?_⟩,
      (ComputeDemandClearing.long_run_iff hcpos hM).2 ⟨hp, by rw [hQ, hp]⟩⟩
    rw [hE, hQ, hp, ← hpE]; unfold energyDemand; ring

/-- **Owners of generation earn exactly their patience rate.** -/
theorem energy_owners_earn_patience {qE δE ρ m f G : ℝ} (hq : 0 < qE) (hG : 0 < G) :
    ComputeClaims.cashFlow (qE * (δE + ρ) + (m + f) - (m + f)) qE δE 0 G / (qE * G) = ρ :=
  ComputeDemandClearing.owners_earn_patience hq hG

/-- Clearing with generation fixed at `G` and fuel cost `f`. -/
def ShortRunE (f G : ℝ) (D : ℝ → ℝ) (p E : ℝ) : Prop :=
  0 < p ∧ 0 ≤ E ∧ E ≤ G ∧ (∀ E', 0 ≤ E' → E' ≤ G → (p - f) * E' ≤ (p - f) * E) ∧ E = D p

/-- **Scarce energy: its price rises above fuel cost and all capacity runs.** -/
theorem energy_scarce {e M a f G p E : ℝ} (he : 0 < e) (hM : 0 < M) (ha : 0 < a) (hf : 0 < f)
    (hG : 0 < G) (hscarce : (a + e * f) * G < e * M) :
    ShortRunE f G (fun x => e * M / (a + e * x)) p E ↔ p = M / G - a / e ∧ E = G := by
  have hpos : ∀ x, 0 < x → 0 < a + e * x := fun x hx => by nlinarith
  constructor
  · rintro ⟨hp, hE, hEG, hmax, hd⟩
    have hEG' : E = G := by
      rcases lt_trichotomy p f with h1 | h1 | h1
      · have hEp : 0 < E := by rw [hd]; have := hpos p hp; positivity
        have := hmax 0 le_rfl hG.le
        nlinarith
      · subst h1
        exfalso
        rw [hd, div_le_iff₀ (hpos p hp)] at hEG
        linarith [mul_comm G (a + e * p)]
      · by_contra hne
        have := hmax G hG.le le_rfl
        have hlt : E < G := lt_of_le_of_ne hEG hne
        nlinarith
    refine ⟨?_, hEG'⟩
    rw [hEG', eq_div_iff (hpos p hp).ne'] at hd
    field_simp
    linarith
  · rintro ⟨hp, hE⟩
    have hpf : f < p := by
      rw [hp, lt_sub_iff_add_lt, lt_div_iff₀ hG]
      have : (f + a / e) * G = (a + e * f) * G / e := by field_simp; ring
      rw [this, div_lt_iff₀ he]; linarith [mul_comm M e]
    have hp0 : 0 < p := hf.trans hpf
    refine ⟨hp0, hE ▸ hG.le, hE.le, fun E' _ hE' => ?_, ?_⟩
    · rw [hE]; exact mul_le_mul_of_nonneg_left hE' (by linarith)
    · rw [hE, hp]
      have : a + e * (M / G - a / e) = e * M / G := by field_simp; ring
      show G = e * M / (a + e * (M / G - a / e))
      rw [this]; field_simp

/-- **Generation is worth adding exactly when the scarcity price beats its holding cost.** -/
theorem generation_pays_iff {M G a e f uE : ℝ} :
    uE < M / G - a / e - f ↔ uE + f < M / G - a / e := by
  constructor <;> intro h <;> linarith

/-- **NEGATIVE: hardware beyond what energy allows earns nothing and costs something.** -/
theorem extra_hardware_idle {p u G e h : ℝ} (hu : 0 < u) (hup : u < p) (hh : 0 ≤ h)
    (hne : h ≠ G / e) :
    ComputeInvestment.value p u (G / e) h < ComputeInvestment.value p u (G / e) (G / e) := by
  obtain ⟨hle, huniq⟩ := ComputeInvestment.hardware_optimal (B := G / e) hu.le hup
  exact lt_of_le_of_ne (hle h hh) fun heq => hne (huniq hu h hh heq)

end EnergySupplyInvestment

#print axioms EnergySupplyInvestment.long_run_general
#print axioms EnergySupplyInvestment.two_markets
#print axioms EnergySupplyInvestment.energy_owners_earn_patience
#print axioms EnergySupplyInvestment.energy_scarce
#print axioms EnergySupplyInvestment.generation_pays_iff
#print axioms EnergySupplyInvestment.extra_hardware_idle
