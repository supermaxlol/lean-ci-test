import ProducedCapitalPath

/-!
# Step B: a constitutional fund inside the produced-capital path

Household `i` pays the share `τ i ∈ [0, 1)` of its date wealth into a fund at the
equilibrium prices of that date. The fund pays the pool out by evidence shares
`σ i ≥ 0` with `∑ σ = 1`. So household `i`'s funded date-`t` wealth is

  `(1 - τ i) * W i t + σ i * ∑ k, τ k * W k t`,

where `W i t` is its Step A wealth (`budRHS`).

Date wealth is linear in the endowment `ω i` and the founding stake `θ₀ i`. So the funded
budgets are exactly the budgets of the Step A economy `E.withFund F`, whose endowments and
founding stakes are pooled and paid out the same way. Step A's existence theorem then
gives an equilibrium with the fund inside every date budget.

What is PROVED here:
* `fund_budget`: the funded wealth identity, for all prices and states.
* `fund_balanced`: the fund pays out exactly what it collects at every date.
* `funded_equilibrium_exists`: a perfect-foresight equilibrium with the fund in every
  date budget, with goods markets clearing on the original endowments.

What stays OPEN: a fund that keeps reserves across dates (a fund that saves through the
technology), and contribution rates that vary by date.
-/

open scoped BigOperators
open Set
open GEOverlap MaximumTheorem ArrowDebreu SequentialEconomy
open ProducedCapitalPath

namespace FundedProducedPath

variable {I J G : Type*} [Fintype I] [Fintype J] [Fintype G]
  [Nonempty I] [Nonempty J] [Nonempty G]
  [DecidableEq G] [DecidableEq J]

/-- A pass-through constitutional fund: contribution rates `τ` and evidence shares `σ`. -/
structure Fund (I : Type*) [Fintype I] where
  τ : I → ℝ
  τ_nonneg : ∀ i, 0 ≤ τ i
  τ_lt_one : ∀ i, τ i < 1
  σ : I → ℝ
  σ_nonneg : ∀ i, 0 ≤ σ i
  σ_sum : ∑ i, σ i = 1

omit [Nonempty I] in
/-- Pooling then paying out conserves the total. -/
theorem pool_sum (F : Fund I) (x : I → ℝ) :
    ∑ i, ((1 - F.τ i) * x i + F.σ i * ∑ k, F.τ k * x k) = ∑ i, x i := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, F.σ_sum, one_mul]
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  ring

omit [Nonempty I] in
theorem pool_pos (F : Fund I) {x : I → ℝ} (hx : ∀ i, 0 < x i) (i : I) :
    0 < (1 - F.τ i) * x i + F.σ i * ∑ k, F.τ k * x k := by
  have h1 : 0 < (1 - F.τ i) * x i := mul_pos (sub_pos.mpr (F.τ_lt_one i)) (hx i)
  have h2 : 0 ≤ F.σ i * ∑ k, F.τ k * x k :=
    mul_nonneg (F.σ_nonneg i) (Finset.sum_nonneg fun k _ => mul_nonneg (F.τ_nonneg k) (hx k).le)
  linarith

variable {T : ℕ}

/-- The Step A economy after the fund pools and pays out endowments and founding stakes. -/
def withFund (E : PFHorizonEconomy I J G T) (F : Fund I) : PFHorizonEconomy I J G T :=
  { E with
    ω := fun i t g => (1 - F.τ i) * E.ω i t g + F.σ i * ∑ k, F.τ k * E.ω k t g
    ω_pos := fun i t g => pool_pos F (x := fun k => E.ω k t g) (fun k => E.ω_pos k t g) i
    θ₀ := fun i j => (1 - F.τ i) * E.θ₀ i j + F.σ i * ∑ k, F.τ k * E.θ₀ k j
    θ₀_pos := fun i j => pool_pos F (x := fun k => E.θ₀ k j) (fun k => E.θ₀_pos k j) i
    θ₀_sum := fun j => by rw [pool_sum F (fun k => E.θ₀ k j), E.θ₀_sum j] }

/-- Value weight of a founding stake in enterprise `j` at date `t`. -/
noncomputable def stakeW (μ : ℝ) (pv : Fin (T + 1) × (G ⊕ J) → ℝ)
    (a : PFHorizonEconomy.AggState T I J G) (t : Fin (T + 1)) (j : J) : ℝ :=
  (if h : 0 < t.val then
      (1 - μ) + μ * max 0 (1 - ∑ i', (a.1 i').2.2 ⟨t.val - 1, by omega⟩ j)
    else 1) *
    (val (pBlk (retrPPF T pv) t) (PFHorizonEconomy.posY (a.2 t j)) + vBlk (retrPPF T pv) t j)

omit [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
/-- Date wealth is linear in the endowment and the founding stake. -/
theorem budRHS_eq (E : PFHorizonEconomy I J G T) (i : I) (pv : Fin (T + 1) × (G ⊕ J) → ℝ)
    (a : PFHorizonEconomy.AggState T I J G) (t : Fin (T + 1)) :
    E.budRHS i pv a t =
      ∑ g, pBlk (retrPPF T pv) t g * E.ω i t g + ∑ j, E.θ₀ i j * stakeW E.μ pv a t j := by
  simp only [PFHorizonEconomy.budRHS, stakeW]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

omit [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
theorem pool_algebra (F : Fund I) (P : G → ℝ) (W : J → ℝ) (ω : I → G → ℝ) (θ : I → J → ℝ)
    (i : I) :
    ∑ g, P g * ((1 - F.τ i) * ω i g + F.σ i * ∑ k, F.τ k * ω k g) +
      ∑ j, ((1 - F.τ i) * θ i j + F.σ i * ∑ k, F.τ k * θ k j) * W j =
    (1 - F.τ i) * (∑ g, P g * ω i g + ∑ j, θ i j * W j) +
      F.σ i * ∑ k, F.τ k * (∑ g, P g * ω k g + ∑ j, θ k j * W j) := by
  have e1 : ∑ g, P g * ((1 - F.τ i) * ω i g + F.σ i * ∑ k, F.τ k * ω k g) =
      (1 - F.τ i) * ∑ g, P g * ω i g + ∑ g, P g * (F.σ i * ∑ k, F.τ k * ω k g) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∑ j, ((1 - F.τ i) * θ i j + F.σ i * ∑ k, F.τ k * θ k j) * W j =
      (1 - F.τ i) * ∑ j, θ i j * W j + ∑ j, (F.σ i * ∑ k, F.τ k * θ k j) * W j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 : ∑ g, P g * (F.σ i * ∑ k, F.τ k * ω k g) =
      F.σ i * ∑ k, F.τ k * ∑ g, P g * ω k g := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ j, (F.σ i * ∑ k, F.τ k * θ k j) * W j =
      F.σ i * ∑ k, F.τ k * ∑ j, θ k j * W j := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e1, e2, h1, h2]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

omit [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
/-- **Funded wealth identity.** In `E.withFund F`, every household's date wealth is its
Step A wealth minus its contribution plus its evidence payout. -/
theorem fund_budget (E : PFHorizonEconomy I J G T) (F : Fund I) (i : I)
    (pv : Fin (T + 1) × (G ⊕ J) → ℝ) (a : PFHorizonEconomy.AggState T I J G)
    (t : Fin (T + 1)) :
    (withFund E F).budRHS i pv a t =
      (1 - F.τ i) * E.budRHS i pv a t + F.σ i * ∑ k, F.τ k * E.budRHS k pv a t := by
  simp only [budRHS_eq]
  exact pool_algebra F (pBlk (retrPPF T pv) t) (stakeW E.μ pv a t)
    (fun k g => E.ω k t g) E.θ₀ i

omit [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
/-- The fund is balanced at every date: total funded wealth equals total Step A wealth. -/
theorem fund_balanced (E : PFHorizonEconomy I J G T) (F : Fund I)
    (pv : Fin (T + 1) × (G ⊕ J) → ℝ) (a : PFHorizonEconomy.AggState T I J G)
    (t : Fin (T + 1)) :
    ∑ i, (withFund E F).budRHS i pv a t = ∑ i, E.budRHS i pv a t := by
  simp only [fund_budget]
  exact pool_sum F (fun i => E.budRHS i pv a t)

omit [Nonempty I] in
/-- **Step B existence.** A finite-horizon perfect-foresight equilibrium with produced
capital in which every household's date budget includes its fund contribution and its
evidence payout, and goods markets clear on the original endowments. -/
theorem funded_equilibrium_exists (E : PFHorizonEconomy I J G T) (F : Fund I)
    (hss : ∀ (i : I) (c c' : Fin (T + 1) → G → ℝ), E.U i c < E.U i c' →
      ∀ α : ℝ, 0 < α → α < 1 → E.U i c < E.U i ((1 - α) • c + α • c')) :
    ∃ pv ∈ PPF T G J, ∃ (hh : I → HHPlan T G J) (y : Fin (T + 1) → J → G → ℝ),
      (∀ t j, y t j ∈ E.Y t j ∧ ∀ y' ∈ E.Y t j, val (pBlk pv t) y' ≤ val (pBlk pv t) (y t j)) ∧
      (∀ i, (∀ t g, 0 ≤ (hh i).1 t g) ∧ (∀ t g, 0 ≤ (hh i).2.1 t g) ∧
        (∀ t j, 0 ≤ (hh i).2.2 t j) ∧
        (∀ t, E.budLHS pv y t (hh i) ≤
          (1 - F.τ i) * E.budRHS i pv (hh, y) t +
            F.σ i * ∑ k, F.τ k * E.budRHS k pv (hh, y) t) ∧
        (∀ x' : HHPlan T G J,
          (∀ t g, 0 ≤ x'.1 t g) → (∀ t g, 0 ≤ x'.2.1 t g) → (∀ t j, 0 ≤ x'.2.2 t j) →
          (∀ t, E.budLHS pv y t x' ≤
            (1 - F.τ i) * E.budRHS i pv (hh, y) t +
              F.σ i * ∑ k, F.τ k * E.budRHS k pv (hh, y) t) →
          E.U i x'.1 ≤ E.U i (hh i).1)) ∧
      (∀ t g, (∑ i, (hh i).1 t g) + (∑ i, PFHorizonEconomy.kOut (hh i).2.1 t g)
        ≤ (∑ i, E.ω i t g) + (∑ i, E.kIn (hh i).2.1 t g) + ∑ j, y t j g) ∧
      (∀ (t : Fin T) j, ∑ i, (hh i).2.2 t j ≤ 1) := by
  obtain ⟨pv, hpv, hh, y, h1, h2, h3, h4⟩ :=
    PFHorizonEconomy.produced_capital_equilibrium_exists (withFund E F) hss
  refine ⟨pv, hpv, hh, y, h1, fun i => ?_, fun t g => ?_, h4⟩
  · obtain ⟨a, b, c, d, e⟩ := h2 i
    refine ⟨a, b, c, fun t => ?_, fun x' h1' h2' h3' hb => e x' h1' h2' h3' fun t => ?_⟩
    · rw [← fund_budget]; exact d t
    · rw [fund_budget]; exact hb t
  · have h := h3 t g
    have hω : ∑ i, (withFund E F).ω i t g = ∑ i, E.ω i t g :=
      pool_sum F (fun i => E.ω i t g)
    rw [hω] at h
    exact h

end FundedProducedPath

#print axioms FundedProducedPath.fund_budget
#print axioms FundedProducedPath.fund_balanced
#print axioms FundedProducedPath.funded_equilibrium_exists
