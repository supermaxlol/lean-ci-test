/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import FirmEntryContestability1805

/-!
# Firm optimisation obstruction and derived contestability
# intensity (Stage 1808)

Status: PARTIAL. Counts unchanged 0 / 2 / 10. Everything is on
the constructive dated economy of Stage 1803 and the firm,
entry and contestability results of Stage 1805. Two exact
points are proved. First, the firm leg cannot be read as
general firm optimisation as stated: Stage 1803 output
`shock * (techA * K + techAc * Kc)` does not contain labour,
so at any positive wage firm profit as a function of labour
hired is strictly decreasing and interior hours `L = card I`
are never a firm optimum, and the wage equals the marginal
product of labour (zero) exactly when `alpha = 1` or output
is zero. Capital increments are exact, and the interior
investment split rule puts positive investment in both
capitals even when their marginal returns differ, so it is
not a return-maximising corner rule unless returns are
equal. Second, the uniform contestability intensity of
Stage 1805 is derived from named bounds: a uniform lower
bound `smin` on aggregate saving and a uniform upper bound
`B` on the legacy base give intensity `rho = smin / B` and
floor `phi = rho * (1 - lam) * (1 - 1 / card) / (1 + rho)`
at every date, by composing the Stage 1805 uniform path
theorem. General firm optimisation with labour inside
production remains OPEN: it needs a production restatement,
not a reinterpretation of the Stage 1803 definitions. The
uniform floor is derived only under the named saving and
base bounds, not from primitives alone.
-/

namespace FirmContestability1808

open ConstructiveDatedEconomy1803
open FirmEntryContestability1805

variable {I J : Type*}

/-! ## Firm labour choice: exact obstruction -/

/-- Firm profit if the firm hires labour `L` at the Stage
1803 wage, holding the state fixed. Output does not depend
on `L`, because labour does not enter Stage 1803
production. -/
noncomputable def firmProfitAtLabour [Fintype I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (L : ℝ) : ℝ :=
  output par t z - wage par t z * L

/-- Output as a function of labour hired is constant: the
Stage 1803 production function has no labour argument. -/
def outputAtLabour (par : DatedPrimitives I J) (t : ℕ)
    (z : DatedState I) (_L : ℝ) : ℝ :=
  output par t z

/-- Output at any labour input equals output at any other. -/
theorem outputAtLabour_const (par : DatedPrimitives I J)
    (t : ℕ) (z : DatedState I) (L₁ L₂ : ℝ) :
    outputAtLabour par t z L₁ = outputAtLabour par t z L₂ :=
  rfl

/-- The output increment from hiring more labour is zero. -/
theorem outputAtLabour_increment (par : DatedPrimitives I J)
    (t : ℕ) (z : DatedState I) (L h : ℝ) :
    outputAtLabour par t z (L + h) - outputAtLabour par t z L
      = 0 := by
  simp [outputAtLabour]

/-- Marginal product of labour in Stage 1803 production:
zero, by the constant-output theorem above. -/
def marginalProductLabour (_par : DatedPrimitives I J)
    (_t : ℕ) (_z : DatedState I) : ℝ :=
  0

/-- Bridge to Stage 1803 profit: hiring the full holder
count at the wage leaves exactly the primitive profit
share. The counterfactual objective agrees with the
model profit at the model's own labour input. -/
theorem firmProfitAtLabour_card_eq_profit [Fintype I]
    [Nonempty I] (par : DatedPrimitives I J) (t : ℕ)
    (z : DatedState I) :
    firmProfitAtLabour par t z (Fintype.card I : ℝ)
      = profit par t z := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [firmProfitAtLabour, wage, labour, profit, hcard]
  ring

/-- The marginal product is the increment quotient: every
nonzero labour increment has zero output gain per unit,
so the quotient equals `marginalProductLabour`. -/
theorem marginalProductLabour_eq_quotient
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (L h : ℝ) (_hh : h ≠ 0) :
    (outputAtLabour par t z (L + h)
        - outputAtLabour par t z L) / h
      = marginalProductLabour par t z := by
  rw [outputAtLabour_increment]
  simp [marginalProductLabour]

/-- At a positive wage, hiring any nonnegative labour earns
the firm at most the profit from hiring none. -/
theorem firmProfitAtLabour_le_zero_labour [Fintype I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (hw : 0 < wage par t z) (L : ℝ) (hL : 0 ≤ L) :
    firmProfitAtLabour par t z L
      ≤ firmProfitAtLabour par t z 0 := by
  unfold firmProfitAtLabour
  have h : 0 ≤ wage par t z * L := mul_nonneg hw.le hL
  simp only [mul_zero, sub_zero]
  linarith

/-- At a positive wage, hiring any positive labour earns
the firm strictly less than hiring none. -/
theorem firmProfitAtLabour_lt_zero_labour_of_pos [Fintype I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (hw : 0 < wage par t z) (L : ℝ) (hL : 0 < L) :
    firmProfitAtLabour par t z L
      < firmProfitAtLabour par t z 0 := by
  unfold firmProfitAtLabour
  have h : 0 < wage par t z * L := mul_pos hw hL
  simp only [mul_zero, sub_zero]
  linarith

/-- Interior hours are not a firm optimum at a positive
wage: hiring `L = card I > 0` earns strictly less than
hiring nobody, because output does not rise with labour. -/
theorem interior_hours_not_optimum [Fintype I] [Nonempty I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (hw : 0 < wage par t z) :
    firmProfitAtLabour par t z (Fintype.card I : ℝ)
      < firmProfitAtLabour par t z 0 := by
  apply firmProfitAtLabour_lt_zero_labour_of_pos par t z hw
  exact_mod_cast Fintype.card_pos

/-- The wage equals the marginal product of labour exactly
when the wage is zero, since that marginal product is
zero. -/
theorem wage_eq_marginalProductLabour_iff [Fintype I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I) :
    wage par t z = marginalProductLabour par t z
      ↔ wage par t z = 0 := by
  simp [marginalProductLabour]

/-- The Stage 1803 wage is zero exactly when `alpha = 1`
(the whole output share is assigned to profit) or output
is zero, given a positive holder count. -/
theorem wage_eq_zero_iff [Fintype I] [Nonempty I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I) :
    wage par t z = 0
      ↔ par.alpha = 1 ∨ output par t z = 0 := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h : wage par t z = 0
      ↔ (1 - par.alpha) * output par t z = 0 := by
    simp [wage, labour, hcard]
  rw [h, mul_eq_zero]
  constructor
  · rintro (h1 | h2)
    · exact Or.inl (by linarith)
    · exact Or.inr h2
  · rintro (h1 | h2)
    · exact Or.inl (by linarith)
    · exact Or.inr h2

/-- Wage equals marginal product of labour exactly in the
degenerate cases `alpha = 1` or zero output. Outside
those cases the labour-share wage rule is not a
marginal-product condition. -/
theorem wage_eq_mpl_iff_alpha_or_output [Fintype I]
    [Nonempty I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I) :
    wage par t z = marginalProductLabour par t z
      ↔ par.alpha = 1 ∨ output par t z = 0 :=
  (wage_eq_marginalProductLabour_iff par t z).trans
    (wage_eq_zero_iff par t z)

/-! ## Capital marginal returns and the split rule -/

/-- Marginal return to productive capital: the exact output
increment per unit of `K`, proved below. -/
def marginalReturnK (par : DatedPrimitives I J) (t : ℕ) : ℝ :=
  par.shock t * par.techA

/-- Marginal return to compute capital: the exact output
increment per unit of `Kc`, proved below. -/
def marginalReturnKc (par : DatedPrimitives I J) (t : ℕ) : ℝ :=
  par.shock t * par.techAc

/-- Exact output increment from raising `K` by `h`, holding
`Kc` and shares fixed. -/
theorem output_increment_K (par : DatedPrimitives I J)
    (t : ℕ) (z : DatedState I) (h : ℝ) :
    output par t { z with K := z.K + h } - output par t z
      = marginalReturnK par t * h := by
  simp [output, marginalReturnK]
  ring

/-- Exact output increment from raising `Kc` by `h`,
holding `K` and shares fixed. -/
theorem output_increment_Kc (par : DatedPrimitives I J)
    (t : ℕ) (z : DatedState I) (h : ℝ) :
    output par t { z with Kc := z.Kc + h } - output par t z
      = marginalReturnKc par t * h := by
  simp [output, marginalReturnKc]
  ring

/-- An interior split share with positive investment puts
positive investment in both capitals, whatever the
marginal returns are. -/
theorem split_positive_both [Fintype I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (hshare0 : 0 < par.invShareK)
    (hshare1 : par.invShareK < 1)
    (hinv : 0 < investment par t z) :
    0 < invK par t z ∧ 0 < invC par t z := by
  constructor
  · exact mul_pos hshare0 hinv
  · unfold invC
    exact mul_pos (by linarith) hinv

/-- Exact complementarity failure in one direction: if
productive capital has the strictly lower marginal return,
the interior split rule still invests positively in it (and
in compute capital), so the split is not the
return-maximising corner unless returns are equal. -/
theorem split_positive_in_lower_return_K [Fintype I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (_hgap : marginalReturnK par t < marginalReturnKc par t)
    (hshare0 : 0 < par.invShareK)
    (hshare1 : par.invShareK < 1)
    (hinv : 0 < investment par t z) :
    0 < invK par t z ∧ 0 < invC par t z :=
  split_positive_both par t z hshare0 hshare1 hinv

/-! ## Uniform contestability intensity from named bounds -/

/-- **Uniform floor derived from named bounds.** Along any
path of states (successor path not required) with mixing
`lam` in `[0, 1)`, at least two holders, nonnegative legacy
base and saving amounts and shares at most one at every
date, a uniform lower bound `smin > 0` on aggregate saving
and a uniform upper bound `B > 0` on the legacy base derive
the Stage 1805 issuance intensity `rho = smin / B` at every
date, hence a uniform positive floor
`phi = rho * (1 - lam) * (1 - 1 / card) / (1 + rho)` with
every successor share at most `1 - phi`. The bounds are
named hypotheses, not derived from primitives alone. -/
theorem uniform_floor_of_bounds [Fintype I]
    (par : DatedPrimitives I J) (z : ℕ → DatedState I)
    {smin B : ℝ}
    (hlam0 : 0 ≤ par.lam) (hlam : par.lam < 1)
    (hn : 2 ≤ Fintype.card I)
    (hV : ∀ t, 0 ≤ legacyBase par t (z t))
    (ha : ∀ t j, 0 ≤ savingAmount par t (z t) j)
    (hx : ∀ t i, (z t).x i ≤ 1)
    (hsmin : 0 < smin) (hB : 0 < B)
    (hsmin_le : ∀ t, smin ≤ aggregateSaving par t (z t))
    (hbase_le : ∀ t, legacyBase par t (z t) ≤ B) :
    ∃ phi : ℝ,
      phi = (smin / B) * (1 - par.lam)
          * (1 - 1 / (Fintype.card I : ℝ)) / (1 + smin / B) ∧
        0 < phi ∧
        ∀ t i, (successor par t (z t)).x i ≤ 1 - phi := by
  set rho : ℝ := smin / B with hrho_def
  set phi : ℝ := rho * (1 - par.lam)
    * (1 - 1 / (Fintype.card I : ℝ)) / (1 + rho) with hphi_def
  have hrho : 0 < rho := div_pos hsmin hB
  have hnR : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  have hfrac : (1 : ℝ) / (Fintype.card I : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hnR
  have hphi_pos : 0 < phi := by
    rw [hphi_def]
    exact div_pos
      (mul_pos (mul_pos hrho (by linarith)) (by linarith))
      (by linarith)
  have hintensity : ∀ t, rho * legacyBase par t (z t)
      ≤ aggregateSaving par t (z t) := by
    intro t
    calc rho * legacyBase par t (z t)
        ≤ rho * B :=
          mul_le_mul_of_nonneg_left (hbase_le t) hrho.le
      _ = smin := by
          rw [hrho_def]
          exact div_mul_cancel₀ smin (ne_of_gt hB)
      _ ≤ aggregateSaving par t (z t) := hsmin_le t
  have hS : ∀ t, 0 < aggregateSaving par t (z t) :=
    fun t => lt_of_lt_of_le hsmin (hsmin_le t)
  have hU : RestatedCanonicalSemantics1802.UniformContestability
      phi rho par.lam (Fintype.card I) :=
    ⟨hrho, hlam, hn, le_rfl⟩
  have hbound := successor_le_of_uniform_path par z hU hlam0
    hV ha hx hS hintensity
  exact ⟨phi, rfl, hphi_pos, hbound⟩

/-! ## Headline PARTIAL assembly -/

/-- **Headline PARTIAL.** At a positive wage, firm profit in
labour hired is maximised at zero hiring and interior hours
are strictly worse; the wage equals the marginal product
of labour exactly when `alpha = 1` or output is zero;
capital output increments are exact at the named marginal
returns; an interior split share with positive investment
invests positively in both capitals even when marginal
returns differ; and named uniform saving and legacy-base
bounds derive a uniform positive contestability floor
along any path. General firm optimisation with labour in
production, and a uniform floor from primitives alone, are
not claimed. -/
theorem headline_PARTIAL [Fintype I] [Nonempty I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (path : ℕ → DatedState I) {smin B : ℝ}
    (hw : 0 < wage par t z)
    (_hgap : marginalReturnK par t ≠ marginalReturnKc par t)
    (hshare0 : 0 < par.invShareK)
    (hshare1 : par.invShareK < 1)
    (hinv : 0 < investment par t z)
    (hlam0 : 0 ≤ par.lam) (hlam : par.lam < 1)
    (hn : 2 ≤ Fintype.card I)
    (hV : ∀ t, 0 ≤ legacyBase par t (path t))
    (ha : ∀ t j, 0 ≤ savingAmount par t (path t) j)
    (hx : ∀ t i, (path t).x i ≤ 1)
    (hsmin : 0 < smin) (hB : 0 < B)
    (hsmin_le : ∀ t, smin ≤ aggregateSaving par t (path t))
    (hbase_le : ∀ t, legacyBase par t (path t) ≤ B) :
    (∀ L : ℝ, 0 ≤ L → firmProfitAtLabour par t z L
        ≤ firmProfitAtLabour par t z 0) ∧
      firmProfitAtLabour par t z (Fintype.card I : ℝ)
        < firmProfitAtLabour par t z 0 ∧
      (wage par t z = marginalProductLabour par t z
        ↔ par.alpha = 1 ∨ output par t z = 0) ∧
      (∀ h : ℝ, output par t { z with K := z.K + h }
          - output par t z = marginalReturnK par t * h) ∧
      (∀ h : ℝ, output par t { z with Kc := z.Kc + h }
          - output par t z = marginalReturnKc par t * h) ∧
      (0 < invK par t z ∧ 0 < invC par t z) ∧
      ∃ phi : ℝ,
        phi = (smin / B) * (1 - par.lam)
            * (1 - 1 / (Fintype.card I : ℝ))
            / (1 + smin / B) ∧
          0 < phi ∧
          ∀ t i, (successor par t (path t)).x i ≤ 1 - phi :=
  ⟨fun L hL =>
      firmProfitAtLabour_le_zero_labour par t z hw L hL,
    interior_hours_not_optimum par t z hw,
    wage_eq_mpl_iff_alpha_or_output par t z,
    fun h => output_increment_K par t z h,
    fun h => output_increment_Kc par t z h,
    split_positive_both par t z hshare0 hshare1 hinv,
    uniform_floor_of_bounds par path hlam0 hlam hn hV ha hx
      hsmin hB hsmin_le hbase_le⟩

/-! ## Concrete witnesses -/

/-- Firm witness at the Stage 1803 witness: wage `3 / 4`,
firm profit `9 / 4` at one unit of labour (the interior
hours `card (Fin 1) = 1`) against `3` at zero hiring. -/
theorem witness_firm_concrete :
    wage witnessPar 0 witnessState = 3 / 4 ∧
      firmProfitAtLabour witnessPar 0 witnessState 1 = 9 / 4 ∧
      firmProfitAtLabour witnessPar 0 witnessState 0 = 3 ∧
      firmProfitAtLabour witnessPar 0 witnessState 1
        < firmProfitAtLabour witnessPar 0 witnessState 0 := by
  norm_num [firmProfitAtLabour, wage, labour, output,
    witnessPar, witnessState]

/-- Investment witness at the Stage 1805 witness: marginal
returns `2` and `1`, investment `3 / 2` split `3 / 4` and
`3 / 4`, so positive investment goes to the lower-return
compute capital despite the return gap. -/
theorem witness_investment_concrete :
    marginalReturnK witnessPar1805 0 = 2 ∧
      marginalReturnKc witnessPar1805 0 = 1 ∧
      investment witnessPar1805 0 witnessState1805 = 3 / 2 ∧
      invK witnessPar1805 0 witnessState1805 = 3 / 4 ∧
      invC witnessPar1805 0 witnessState1805 = 3 / 4 ∧
      0 < invC witnessPar1805 0 witnessState1805 ∧
      marginalReturnKc witnessPar1805 0
        < marginalReturnK witnessPar1805 0 := by
  norm_num [marginalReturnK, marginalReturnKc, invK, invC,
    investment, aggregateSaving, savingAmount, saveRate,
    income, nonLabourIncome, wage, labour, dividend, retained,
    profit, output, Fin.sum_univ_two, witnessPar1805,
    witnessState1805]

/-- Uniform-floor witness: the derived-bounds theorem
applied to the constant Stage 1805 witness path with
`smin = 3 / 4` and `B = 7 / 4`, giving `rho = 3 / 7` and
floor `phi = 3 / 40`, exactly the earned floor of Stage
1805. Successor share `0` is at most `1 - 3 / 40` at every
date. -/
theorem witness_uniform_concrete :
    ∃ phi : ℝ, phi = 3 / 40 ∧ 0 < phi ∧
      (∀ t i, (successor witnessPar1805 t
          witnessState1805).x i ≤ 1 - phi) ∧
      (successor witnessPar1805 0 witnessState1805).x 0
        ≤ 1 - 3 / 40 := by
  obtain ⟨phi, hphi, hphi_pos, hbound⟩ :=
    uniform_floor_of_bounds witnessPar1805
      (fun _ => witnessState1805)
      (smin := 3 / 4) (B := 7 / 4)
      (by norm_num [witnessPar1805])
      (by norm_num [witnessPar1805])
      (by norm_num)
      (by
        intro t
        norm_num [legacyBase, legacyValue, retained, profit,
          output, witnessPar1805, witnessState1805])
      (by
        intro t j
        fin_cases j <;>
          norm_num [savingAmount, saveRate, income,
            nonLabourIncome, wage, labour, dividend, retained,
            profit, output, Fin.sum_univ_two, witnessPar1805,
            witnessState1805])
      (by
        intro t i
        fin_cases i <;> norm_num [witnessState1805])
      (by norm_num)
      (by norm_num)
      (by
        intro t
        norm_num [aggregateSaving, savingAmount, saveRate,
          income, nonLabourIncome, wage, labour, dividend,
          retained, profit, output, Fin.sum_univ_two,
          witnessPar1805, witnessState1805])
      (by
        intro t
        norm_num [legacyBase, legacyValue, retained, profit,
          output, witnessPar1805, witnessState1805])
  have hphi40 : phi = 3 / 40 := by
    rw [hphi]
    norm_num [witnessPar1805]
  have hshare := hbound 0 0
  rw [hphi40] at hshare
  exact ⟨phi, hphi40, hphi_pos, hbound, hshare⟩

/-- Non-vacuity witness applying the headline itself at
the Stage 1805 two-holder witness and constant path, with
`smin = 3 / 4`, `B = 7 / 4`, and floor `3 / 40`. The
constant path is a hypothesis instance, not a claim that
it is the successor iteration. -/
theorem headline_witness :
    (∀ L : ℝ, 0 ≤ L →
        firmProfitAtLabour witnessPar1805 0 witnessState1805 L
          ≤ firmProfitAtLabour witnessPar1805 0
              witnessState1805 0) ∧
      firmProfitAtLabour witnessPar1805 0 witnessState1805
          (Fintype.card (Fin 2) : ℝ)
        < firmProfitAtLabour witnessPar1805 0
            witnessState1805 0 ∧
      (wage witnessPar1805 0 witnessState1805
          = marginalProductLabour witnessPar1805 0
              witnessState1805
        ↔ witnessPar1805.alpha = 1
          ∨ output witnessPar1805 0 witnessState1805 = 0) ∧
      (∀ h : ℝ, output witnessPar1805 0
            { witnessState1805 with
                K := witnessState1805.K + h }
          - output witnessPar1805 0 witnessState1805
        = marginalReturnK witnessPar1805 0 * h) ∧
      (∀ h : ℝ, output witnessPar1805 0
            { witnessState1805 with
                Kc := witnessState1805.Kc + h }
          - output witnessPar1805 0 witnessState1805
        = marginalReturnKc witnessPar1805 0 * h) ∧
      (0 < invK witnessPar1805 0 witnessState1805 ∧
        0 < invC witnessPar1805 0 witnessState1805) ∧
      ∃ phi : ℝ,
        phi = ((3 / 4) / (7 / 4)) * (1 - witnessPar1805.lam)
            * (1 - 1 / (Fintype.card (Fin 2) : ℝ))
            / (1 + (3 / 4) / (7 / 4)) ∧
          0 < phi ∧
          ∀ t i, (successor witnessPar1805 t
              witnessState1805).x i ≤ 1 - phi := by
  apply headline_PARTIAL witnessPar1805 0 witnessState1805
    (fun _ => witnessState1805) (smin := 3 / 4) (B := 7 / 4)
  · norm_num [wage, labour, output, witnessPar1805,
      witnessState1805]
  · norm_num [marginalReturnK, marginalReturnKc, witnessPar1805]
  · norm_num [witnessPar1805]
  · norm_num [witnessPar1805]
  · norm_num [investment, aggregateSaving, savingAmount, saveRate,
      income, nonLabourIncome, wage, labour, dividend, retained,
      profit, output, Fin.sum_univ_two, witnessPar1805,
      witnessState1805]
  · norm_num [witnessPar1805]
  · norm_num [witnessPar1805]
  · norm_num
  · intro t
    norm_num [legacyBase, legacyValue, retained, profit, output,
      witnessPar1805, witnessState1805]
  · intro t j
    fin_cases j <;> norm_num [savingAmount, saveRate, income,
      nonLabourIncome, wage, labour, dividend, retained, profit,
      output, Fin.sum_univ_two, witnessPar1805, witnessState1805]
  · intro t i
    fin_cases i <;> norm_num [witnessState1805]
  · norm_num
  · norm_num
  · intro t
    norm_num [aggregateSaving, savingAmount, saveRate, income,
      nonLabourIncome, wage, labour, dividend, retained, profit,
      output, Fin.sum_univ_two, witnessPar1805, witnessState1805]
  · intro t
    norm_num [legacyBase, legacyValue, retained, profit, output,
      witnessPar1805, witnessState1805]

/-- NEGATIVE dropping the positive-wage hypothesis. With
`alpha = 2` the wage is `-3`, and hiring one unit earns
strictly more than hiring none, so the interior-hours
conclusion fails in the same Stage 1803 model. -/
theorem negative_wage_NEGATIVE :
    wage { witnessPar with alpha := 2 } 0 witnessState = -3 ∧
      ¬ firmProfitAtLabour { witnessPar with alpha := 2 }
          0 witnessState 1
        < firmProfitAtLabour { witnessPar with alpha := 2 }
            0 witnessState 0 := by
  constructor
  · norm_num [wage, labour, output, witnessPar, witnessState]
  · norm_num [firmProfitAtLabour, wage, labour, output,
      witnessPar, witnessState]

/-! ## NEGATIVE examples -/

/-- **NEGATIVE floor not earned and interior hours not a
firm optimum.** The Stage 1805 floor `1 / 8` is not earned
at its witness (earned floor `3 / 40`), composed from
Stage 1805; and at the Stage 1803 witness the wage `3 / 4`
is not the marginal product of labour and interior hours
`L = 1` do not maximise firm profit, since zero hiring
earns strictly more. -/
theorem floor_and_firm_NEGATIVE :
    (¬ (successor witnessPar1805 0 witnessState1805).x 0
        ≤ 1 - 1 / 8 ∧
      earnedFloor witnessPar1805 0 witnessState1805 = 3 / 40 ∧
      earnedFloor witnessPar1805 0 witnessState1805
        < 1 / 8) ∧
    wage witnessPar 0 witnessState = 3 / 4 ∧
    ¬ wage witnessPar 0 witnessState
        = marginalProductLabour witnessPar 0 witnessState ∧
    firmProfitAtLabour witnessPar 0 witnessState 1
      < firmProfitAtLabour witnessPar 0 witnessState 0 ∧
    ¬ ∀ L : ℝ, 0 ≤ L →
        firmProfitAtLabour witnessPar 0 witnessState L
          ≤ firmProfitAtLabour witnessPar 0 witnessState 1 := by
  have hfloor := floor_not_earned_NEGATIVE
  have hfirm := witness_firm_concrete
  refine ⟨⟨hfloor.2.1, hfloor.2.2.1, hfloor.2.2.2⟩,
    hfirm.1, ?_, hfirm.2.2.2, ?_⟩
  · rw [hfirm.1]
    norm_num [marginalProductLabour]
  · intro h
    have h0 := h 0 le_rfl
    rw [hfirm.2.2.1, hfirm.2.1] at h0
    norm_num at h0

/-- **NEGATIVE split rule is not a return-maximising
corner.** At the Stage 1805 witness the marginal returns
differ (`2` against `1`) yet the split rule invests
`3 / 4` in each capital, including the lower-return one. -/
theorem investment_split_NEGATIVE :
    marginalReturnK witnessPar1805 0
        ≠ marginalReturnKc witnessPar1805 0 ∧
      0 < invK witnessPar1805 0 witnessState1805 ∧
      0 < invC witnessPar1805 0 witnessState1805 ∧
      marginalReturnKc witnessPar1805 0
        < marginalReturnK witnessPar1805 0 := by
  have h := witness_investment_concrete
  refine ⟨?_, by rw [h.2.2.2.1]; norm_num, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2⟩
  rw [h.1, h.2.1]
  norm_num

end FirmContestability1808

#print axioms FirmContestability1808.headline_PARTIAL
#print axioms FirmContestability1808.uniform_floor_of_bounds
#print axioms FirmContestability1808.interior_hours_not_optimum
#print axioms FirmContestability1808.witness_firm_concrete
#print axioms FirmContestability1808.witness_uniform_concrete
#print axioms FirmContestability1808.floor_and_firm_NEGATIVE
#print axioms FirmContestability1808.investment_split_NEGATIVE
#print axioms FirmContestability1808.headline_witness
#print axioms FirmContestability1808.negative_wage_NEGATIVE
#print axioms FirmContestability1808.firmProfitAtLabour_card_eq_profit
#print axioms FirmContestability1808.marginalProductLabour_eq_quotient
