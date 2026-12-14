import ForwardFormation
import FormedCycle

/-! Stage 797 (draft): the first-date continuation claim derived from the cycle's own seeding mechanism.

795 takes the continuation map `C : holdings → value` as a supplied primitive. Here its first-date part is derived
from 791's actual mechanism: after formation, state `s` and operating loss `L s`, the fund is seeded with the
buffer left after the loss plus the contribution `τ₀` of every buyer's resources, and the fund pays out the share
`ρ` at date 1. With PRO-RATA fund shares (`ω_i = a_i / Σ a`, ownership of the fund follows ownership of the
issue), buyer `i`'s date-1 reserve income is `a_i · claim(Σ a) s`, where

  `claim A s = ρ (max(B − L s, 0) + τ₀ (Σ_i y_i(s) + A (x(s) − ℓ(s)))) / A`

(`y_i` incomes, `x` output per unit, `ℓ` owners' per-unit loss). The per-unit claim depends on holdings ONLY
through their total, because buyers' resources sum to total income plus total holdings times net output.

(i)   `seed_total`: `Σ_i res_i = Σ_i y_i + (Σ_i a_i)(x − ℓ)` (791's resources).
(ii)  `prorata_income`: with pro-rata shares, `ω_i ρ B₁ = a_i · claim(Σ a)`: the seeded fund's first payout is a
      per-unit claim.
(iii) `claim_nonneg`, `claim_mem`: under 791's loss bound the claim at `supply` is nonnegative in every state and
      lies in the box `[0, M]` with the explicit `M = Σ_s claim(supply) s`.
(iv)  `seeded_forward`: hence (795 (v)) a forward-looking formation equilibrium in which buyers price this derived
      claim EXISTS iff 399's cost-demand condition holds when a unit pays `output + claim(supply)`, and it is UNIQUE.
      No continuity or fixed-point assumption is needed.

Not claimed: the claims of LATER dates. From date 2 on, the 788 fund path depends on the whole distribution of
savings (through the date equilibria, the dividend and admitted claims), and each executed date depends on the
evidence certificate, which can switch discontinuously. Deriving a continuous continuation map for the whole
stream (795 (iii)) from 788 needs continuity of the multi-issue equilibrium in incomes and a gating rule that does
not depend on holdings; that stays OPEN. -/
noncomputable section
open scoped BigOperators
open Set Finset
open scoped Classical

namespace SeededClaim
open PrimaryCRRA VoluntaryPrimaryMarket PrimaryCRRAFormation ForwardFormation

variable {I S : Type*} [Fintype I] [Fintype S]

/-- The derived first-date per-unit claim. -/
def claim (Pl : Plan) (E : Economy I S) (L : S → ℝ) (ρ τ0 : ℝ) (A : ℝ) (s : S) : ℝ :=
  ρ * (max (Pl.buffer - L s) 0 + τ0 * (∑ i, (E.buyers i).income s
    + A * (E.output s - FormedCycle.unitLoss Pl (L s)))) / A

/-- The seeded fund (791). -/
def fund1 (Pl : Plan) (E : Economy I S) (L : S → ℝ) (τ0 : ℝ) (a : I → ℝ) (s : S) : ℝ :=
  max (Pl.buffer - L s) 0 + τ0 * ∑ i, FormedCycle.resources Pl E a s (L s) i

omit [Fintype S] in
/-- (i) Resources sum to total income plus total holdings times net output. -/
theorem seed_total (Pl : Plan) (E : Economy I S) (a : I → ℝ) (s : S) (L : ℝ) :
    ∑ i, FormedCycle.resources Pl E a s L i
      = ∑ i, (E.buyers i).income s + (∑ i, a i) * (E.output s - FormedCycle.unitLoss Pl L) := by
  unfold FormedCycle.resources
  rw [sum_add_distrib, sum_mul]

omit [Fintype S] in
/-- (ii) With pro-rata fund shares the first payout is a per-unit claim on total holdings. -/
theorem prorata_income (Pl : Plan) (E : Economy I S) (L : S → ℝ) (ρ τ0 : ℝ) (a : I → ℝ) (i : I) (s : S) :
    a i / (∑ i, a i) * (ρ * fund1 Pl E L τ0 a s) = a i * claim Pl E L ρ τ0 (∑ i, a i) s := by
  unfold fund1 claim
  rw [seed_total, div_mul_eq_mul_div, mul_div_assoc]

omit [Fintype S] in
/-- (iii) The claim is nonnegative under 791's loss bound. -/
theorem claim_nonneg (Pl : Plan) (E : Economy I S) {L : S → ℝ} {ρ τ0 : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ0)
    (hL : ∀ s, max (L s - Pl.buffer) 0 ≤ supply Pl * E.output s) (s : S) :
    0 ≤ claim Pl E L ρ τ0 (supply Pl) s := by
  unfold claim
  have hS := FormedCycle.supply_pos Pl
  have hu : FormedCycle.unitLoss Pl (L s) ≤ E.output s := by
    unfold FormedCycle.unitLoss; rw [div_le_iff₀ hS]; linarith [hL s]
  have hy : 0 ≤ ∑ i, (E.buyers i).income s := sum_nonneg fun i _ => ((E.buyers i).income_pos s).le
  have hn : 0 ≤ max (Pl.buffer - L s) 0 + τ0 * (∑ i, (E.buyers i).income s
      + supply Pl * (E.output s - FormedCycle.unitLoss Pl (L s))) :=
    add_nonneg (le_max_right _ _) (mul_nonneg hτ (add_nonneg hy (mul_nonneg hS.le (sub_nonneg.2 hu))))
  exact div_nonneg (mul_nonneg hρ hn) hS.le

/-- (iii) The claim lies in an explicit box. -/
theorem claim_mem (Pl : Plan) (E : Economy I S) {L : S → ℝ} {ρ τ0 : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ0)
    (hL : ∀ s, max (L s - Pl.buffer) 0 ≤ supply Pl * E.output s) :
    claim Pl E L ρ τ0 (supply Pl) ∈ box (∑ s, claim Pl E L ρ τ0 (supply Pl) s) :=
  ⟨fun s => claim_nonneg Pl E hρ hτ hL s,
    fun s => single_le_sum (fun s' _ => claim_nonneg Pl E hρ hτ hL s') (mem_univ s)⟩

/-- (iv) Forward-looking formation pricing the derived first-date claim: exists iff cost-demand, unique. -/
theorem seeded_forward (Pl : Plan) (E : Economy I S) {L : S → ℝ} {ρ τ0 : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ0)
    (hL : ∀ s, max (L s - Pl.buffer) 0 ≤ supply Pl * E.output s) :
    ((∃ V q a, Forward Pl E (∑ s, claim Pl E L ρ τ0 (supply Pl) s)
        (fun a => claim Pl E L ρ τ0 (∑ i, a i)) V q a) ↔
      supply Pl ≤ aggregate (lift E (∑ s, claim Pl E L ρ τ0 (supply Pl) s) (claim Pl E L ρ τ0 (supply Pl)))
        (floorPrice Pl)) ∧
    ∀ {V W : S → ℝ} {p q : ℝ} {a b : I → ℝ},
      Forward Pl E (∑ s, claim Pl E L ρ τ0 (supply Pl) s) (fun a => claim Pl E L ρ τ0 (∑ i, a i)) V p a →
      Forward Pl E (∑ s, claim Pl E L ρ τ0 (supply Pl) s) (fun a => claim Pl E L ρ τ0 (∑ i, a i)) W q b →
      V = W ∧ p = q ∧ a = b :=
  forward_prorata (c := claim Pl E L ρ τ0) (claim_mem Pl E hρ hτ hL)

#print axioms SeededClaim.seed_total
#print axioms SeededClaim.prorata_income
#print axioms SeededClaim.claim_nonneg
#print axioms SeededClaim.claim_mem
#print axioms SeededClaim.seeded_forward

end SeededClaim

end
