import BeliefVote
import BeliefLink
import StatePrices

/-! Stage 646 (draft): the continuous equilibrium family that stage 645 assumes, for log holders under spanning.

Stage 645 found a foreseen share-weighted majority design when owners disagree, GIVEN a family of price equilibria
indexed by the anticipated design `τ` with incomes and holdings continuous in `τ`. Here that family is built.

Setting: as many firms as states, payoff matrix `Rm τ` (continuous in `τ`, invertible for every `τ`; the voted
firm's column is the design mixture, the others fixed), share supply `X0`, log households with savings `S h > 0` and
beliefs `π h` (positive, summing to one), aggregate return `Rt τ s = pay (Rm τ) X0 s / ∑ S > 0`.

(i)   The candidate (stages 528/536/544/644): payoffs `c h τ = W (Rt τ) S π h`, share prices
      `q τ j = ∑ s (P s / Rt τ s) Rm τ s j`, portfolios `v h τ = (Rm τ)⁻¹ c h τ`.
(ii)  `pay_v`, `budget`, `optimal`, `clears`: it IS an equilibrium at every `τ`: each portfolio pays `c`, costs
      exactly `S h`, beats every positive-payoff portfolio on the budget, and holdings add up to the supply `X0`.
      (By 644 it is also the only possible payoff allocation.)
(iii) `v_cont`, `c_cont`: payoffs and portfolios are continuous in `τ` (`M⁻¹ = det⁻¹ • adjugate`, Cramer).
(iv)  `foreseen_equilibrium`: so 645 applies with `A h τ s = c + v_{j0} (D0 s − Rm τ s j0)` (income if design 0 is
      run), `B` likewise with `D1`, weights `w h τ = v h τ j0`: there is a design mixture `τ ∈ [0, 1]` that is the
      holding-weighted median of the favourite designs of holders who anticipate `τ`, and `τ` comes with a full
      equilibrium.

Hypotheses kept: incomes `A`, `B` positive and holdings of the voted firm positive along the family (checkable for
given data; e.g. payoffs nonnegative and no short positions), and the designs differ in some state.
So 514's different-beliefs case is CLOSED for log holders under spanning; general CRRA or incomplete spanning would
need continuity of a non-explicit equilibrium, still OPEN.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open Finset Matrix

namespace VoteContinuity
open SpannedPortfolio (pay)

variable {Sx Hh : Type*} [Fintype Sx] [DecidableEq Sx] [Fintype Hh] [DecidableEq Hh] [Nonempty Hh]

variable (Rm : ℝ → Matrix Sx Sx ℝ) (X0 : Sx → ℝ) (S : Hh → ℝ) (π : Hh → Sx → ℝ)

/-- Aggregate gross return. -/
def Rt (τ : ℝ) (s : Sx) : ℝ := pay (Rm τ) X0 s / ∑ h, S h

/-- Equilibrium payoffs. -/
def c (h : Hh) (τ : ℝ) : Sx → ℝ := BeliefGrowth.W (Rt Rm X0 S τ) S π h

/-- Share prices. -/
def q (τ : ℝ) (j : Sx) : ℝ := ∑ s, BeliefGrowth.P S π s / Rt Rm X0 S τ s * Rm τ s j

/-- Portfolios. -/
def v (h : Hh) (τ : ℝ) : Sx → ℝ := (Rm τ)⁻¹ *ᵥ c Rm X0 S π h τ

variable {Rm X0 S π}

omit [DecidableEq Hh] [Nonempty Hh] in
theorem pay_v (hdet : ∀ τ, IsUnit (Rm τ).det) (h : Hh) (τ : ℝ) :
    pay (Rm τ) (v Rm X0 S π h τ) = c Rm X0 S π h τ := by
  rw [StatePrices.pay_eq, v, mulVec_mulVec, mul_nonsing_inv _ (hdet τ), one_mulVec]

omit [DecidableEq Hh] in
theorem budget (hdet : ∀ τ, IsUnit (Rm τ).det) (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s)
    (hπ1 : ∀ h, ∑ s, π h s = 1) (hRt : ∀ τ s, 0 < Rt Rm X0 S τ s) (h : Hh) (τ : ℝ) :
    ∑ j, q Rm X0 S π τ j * v Rm X0 S π h τ j = S h := by
  rw [SpannedPortfolio.cost_eq (q := q Rm X0 S π τ) (p := fun s => BeliefGrowth.P S π s / Rt Rm X0 S τ s) (fun j => rfl),
    pay_v hdet, c, LogPortfolio.market_rule hS hπ (hRt τ) h]
  exact LogPortfolio.opt_budget (fun s => div_pos (BeliefGrowth.P_pos hS hπ s) (hRt τ s)) (hπ1 h)

omit [DecidableEq Hh] in
theorem optimal (hdet : ∀ τ, IsUnit (Rm τ).det) (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s)
    (hπ1 : ∀ h, ∑ s, π h s = 1) (hRt : ∀ τ s, 0 < Rt Rm X0 S τ s) (h : Hh) (τ : ℝ) {v' : Sx → ℝ}
    (hv' : ∀ s, 0 < pay (Rm τ) v' s) (hb : ∑ j, q Rm X0 S π τ j * v' j = S h) :
    LogPortfolio.EU (π h) (pay (Rm τ) v') ≤ LogPortfolio.EU (π h) (pay (Rm τ) (v Rm X0 S π h τ)) := by
  rw [pay_v hdet, c, LogPortfolio.market_rule hS hπ (hRt τ) h]
  exact SpannedPortfolio.shares_optimal (fun j => rfl) (hS h) (hπ h) (hπ1 h)
    (fun s => div_pos (BeliefGrowth.P_pos hS hπ s) (hRt τ s)) hv' hb

omit [DecidableEq Hh] in
theorem clears (hdet : ∀ τ, IsUnit (Rm τ).det) (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) (τ : ℝ) :
    ∑ h, v Rm X0 S π h τ = X0 := by
  have hA : 0 < ∑ h, S h := sum_pos (fun h _ => hS h) univ_nonempty
  have hc : ∑ h, c Rm X0 S π h τ = Rm τ *ᵥ X0 := by
    funext s
    rw [Finset.sum_apply]
    unfold c
    rw [BeliefGrowth.clears hS hπ, Rt, ← StatePrices.pay_eq]
    field_simp
  have e : ∑ h, v Rm X0 S π h τ = (Rm τ)⁻¹ *ᵥ ∑ h, c Rm X0 S π h τ := by
    funext j
    simp only [v, Finset.sum_apply, mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [e, hc, mulVec_mulVec, nonsing_inv_mul _ (hdet τ), one_mulVec]

omit [DecidableEq Sx] [DecidableEq Hh] [Nonempty Hh] in
theorem c_cont (hRm : ∀ s j, Continuous fun τ => Rm τ s j) (h : Hh) (s : Sx) :
    Continuous fun τ => c Rm X0 S π h τ s := by
  unfold c BeliefGrowth.W Rt pay
  fun_prop

omit [DecidableEq Hh] [Nonempty Hh] in
theorem v_cont (hRm : ∀ s j, Continuous fun τ => Rm τ s j) (hdet : ∀ τ, IsUnit (Rm τ).det) (h : Hh)
    (j : Sx) : Continuous fun τ => v Rm X0 S π h τ j := by
  have hM : Continuous Rm := continuous_pi fun s => continuous_pi fun j => hRm s j
  have hd : Continuous fun τ => (Rm τ).det := hM.matrix_det
  have hdne : ∀ τ, (Rm τ).det ≠ 0 := fun τ => (hdet τ).ne_zero
  have hadj : Continuous fun τ => (Rm τ).adjugate := hM.matrix_adjugate
  have hinv : ∀ a b, Continuous fun τ => (Rm τ)⁻¹ a b := fun a b => by
    have e : (fun τ => (Rm τ)⁻¹ a b) = fun τ => ((Rm τ).det)⁻¹ * (Rm τ).adjugate a b := by
      funext τ
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    rw [e]
    exact (hd.inv₀ hdne).mul ((continuous_apply b).comp ((continuous_apply a).comp hadj))
  unfold v
  simp only [mulVec, dotProduct]
  exact continuous_finsetSum _ fun s _ => (hinv j s).mul (c_cont hRm h s)

/-- Income of holder `h` under design payoff `D` for the voted firm `j0`, with the holdings formed at `τ`. -/
def inc (j0 : Sx) (D : Sx → ℝ) (h : Hh) (τ : ℝ) (s : Sx) : ℝ :=
  c Rm X0 S π h τ s + v Rm X0 S π h τ j0 * (D s - Rm τ s j0)

omit [DecidableEq Hh] [Nonempty Hh] in
/-- (iv) A foreseen holding-weighted majority design, with a full equilibrium at it. -/
theorem foreseen_equilibrium (hRm : ∀ s j, Continuous fun τ => Rm τ s j) (hdet : ∀ τ, IsUnit (Rm τ).det)
    (hπ : ∀ h s, 0 < π h s) {j0 : Sx} {D0 D1 : Sx → ℝ}
    (hA : ∀ h τ s, 0 < inc (Rm := Rm) (X0 := X0) (S := S) (π := π) j0 D0 h τ s)
    (hB : ∀ h τ s, 0 < inc (Rm := Rm) (X0 := X0) (S := S) (π := π) j0 D1 h τ s)
    (hvpos : ∀ h τ, 0 < v Rm X0 S π h τ j0) (hD : ∃ s, D0 s ≠ D1 s) :
    ∃ fav : Hh → ℝ → ℝ, (∀ h τ, fav h τ ∈ Set.Icc (0 : ℝ) 1) ∧
      ∃ τ ∈ Set.Icc (0 : ℝ) 1,
        ∑ h, v Rm X0 S π h τ j0 ≤ 2 * ∑ h ∈ univ.filter (fun h => fav h τ ≤ τ), v Rm X0 S π h τ j0 ∧
        ∑ h, v Rm X0 S π h τ j0 ≤ 2 * ∑ h ∈ univ.filter (fun h => τ ≤ fav h τ), v Rm X0 S π h τ j0 := by
  obtain ⟨s0, hs0⟩ := hD
  have hinc : ∀ (D : Sx → ℝ) h s, Continuous fun τ =>
      inc (Rm := Rm) (X0 := X0) (S := S) (π := π) j0 D h τ s := fun D h s => by
    unfold inc
    exact (c_cont hRm h s).add ((v_cont hRm hdet h j0).mul (continuous_const.sub (hRm s j0)))
  obtain ⟨fav, hfav, τ, hτ, h1, h2⟩ := BeliefVote.foreseen_vote (δ := fun _ => (0 : ℝ))
    (fun _ => by norm_num) (fun h s => (hπ h s).le) (hinc D0) (hinc D1) hA hB
    (fun h τ => ⟨s0, hπ h s0, fun e => by
      unfold inc at e
      have := add_left_cancel e
      have h3 := mul_left_cancel₀ (hvpos h τ).ne' this
      exact hs0 (sub_left_inj.1 h3)⟩)
    (fun h => v_cont hRm hdet h j0) (fun h τ => (hvpos h τ).le)
  exact ⟨fav, fun h τ => (hfav h τ).1, τ, hτ, h1, h2⟩

end VoteContinuity

end

#print axioms VoteContinuity.budget
#print axioms VoteContinuity.optimal
#print axioms VoteContinuity.clears
#print axioms VoteContinuity.v_cont
#print axioms VoteContinuity.foreseen_equilibrium
