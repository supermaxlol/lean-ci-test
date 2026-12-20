/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import EnterpriseInvest
import RightsObligations
import ClaimsCycle
import ReserveExit

/-!
# From recognised obligations to financing and ownership claims (Stage 1067)

An obligation becomes a claim, first held by its payee. A claim can be sold to a funder or turned
into ownership units. Neither changes what is owed.

* `assign_keeps`: selling a claim changes only who holds it, never the payer, amount or source.
* `total_assign`: selling any set of claims leaves the total of all claims unchanged.
* `claims_total`: the claims of a book of obligations total exactly what the book owes, and
  `claims_source`: each claim carries an obligation of the book.
* `sale_zero_sum`: when a funder buys a claim of amount `m` at price `p` and the payer later pays
  `m` to the funder, the three payments add up to zero. The payee gets `p` now, the funder gets
  `m - p`, and no rate of interest enters.
* `sale_gain_nonneg`: a funder who pays no more than the claim never loses at settlement.
* `units_value`: a claim of amount `m` turned into ownership units at value `v > 0` gives `m / v`
  units, worth exactly `m`.

* `waterfall_sum`, `waterfall_le`, `senior_first`, `exhaustion`: a priority waterfall pays the
  smaller of pool and claims, never overpays a claim, pays seniors first, and either pays all or
  uses up the pool.
* `loss_conservation`: a loss splits into absorbed and uncovered parts that add back to it.
* `par_trilemma`: assets below par claims, with no outside absorber, leave someone paid below par.
  `reserved_par`: full reserves make par payment feasible. `nav_total`: pro rata payment at net
  asset value pays out exactly the assets.

Built on earlier stages: `issue_raises` is Stage 1012's `raised`. Units issued at their value
raise exactly the investment they finance, the same accounting as `units_value`. The pool bound and pro rata rule are Stage 502's
(`pool_bound_502`, `pro_rata_502`); the run results are Stage 1033's (`full_run_1033`,
`run_incentive_1033`).

**Not claimed here.** The price at which claims trade, or the unit value. Their link to the
equilibrium prices of the productive economy (Stage 1024) is not proved here.
-/

namespace FinancingClaims

open EscPrimitives

variable {P : Type*}

/-- A claim: an obligation and who holds the right to its payment. -/
structure Claim (P : Type*) where
  ob : Obligation P
  holder : P

/-- The claim an obligation gives its payee. -/
def ofOblig (o : Obligation P) : Claim P := ⟨o, o.payee⟩

/-- Sell a claim to `f`. -/
def assign (c : Claim P) (f : P) : Claim P := { c with holder := f }

/-- Total amount of a list of claims. -/
def total (cs : List (Claim P)) : ℕ := (cs.map fun c => c.ob.amount).sum

theorem assign_keeps (c : Claim P) (f : P) :
    (assign c f).ob = c.ob ∧ (assign c f).holder = f := ⟨rfl, rfl⟩

theorem total_assign (cs : List (Claim P)) (sold : Claim P → Prop) [DecidablePred sold]
    (f : P) : total (cs.map fun c => if sold c then assign c f else c) = total cs := by
  unfold total
  congr 1
  rw [List.map_map]
  exact List.map_congr_left fun c _ => by by_cases h : sold c <;> simp [h, assign]

theorem claims_total (os : List (Obligation P)) :
    total (os.map ofOblig) = RightsObligations.total os := by
  simp [total, RightsObligations.total, ofOblig, List.map_map, Function.comp_def]

theorem claims_source {os : List (Obligation P)} {c : Claim P} (hc : c ∈ os.map ofOblig) :
    c.ob ∈ os ∧ c.holder = c.ob.payee := by
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hc
  exact ⟨ho, rfl⟩

/-- The three payments of a claim sale and its settlement sum to zero. -/
theorem sale_zero_sum (m p : ℤ) : (-m) + p + (m - p) = 0 := by ring

theorem sale_gain_nonneg {m p : ℤ} (h : p ≤ m) : 0 ≤ m - p := by linarith

theorem units_value {m v : ℝ} (hv : 0 < v) : (m / v) * v = m := div_mul_cancel₀ m hv.ne'

/-- Stage 1012: units issued at value raise the investment. -/
alias issue_raises := EnterpriseInvest.raised

/-! ### Claims waterfalls, loss and par backing -/

/-- A priority waterfall: the pool pays each claim in order, as far as it lasts. -/
def waterfall : ℕ → List ℕ → List ℕ
  | _, [] => []
  | P, c :: cs => min P c :: waterfall (P - min P c) cs

theorem waterfall_length (P : ℕ) (cs : List ℕ) : (waterfall P cs).length = cs.length := by
  induction cs generalizing P with
  | nil => rfl
  | cons c cs ih => simp [waterfall, ih]

/-- The waterfall pays out the smaller of the pool and the total claim. -/
theorem waterfall_sum (P : ℕ) (cs : List ℕ) : (waterfall P cs).sum = min P cs.sum := by
  induction cs generalizing P with
  | nil => simp [waterfall]
  | cons c cs ih => simp only [waterfall, List.sum_cons, ih]; omega

/-- No claim is paid more than it is owed. -/
theorem waterfall_le (P : ℕ) (cs : List ℕ) :
    ∀ i (h1 : i < (waterfall P cs).length) (h2 : i < cs.length), (waterfall P cs)[i] ≤ cs[i] := by
  induction cs generalizing P with
  | nil => intro i h1 h2; simp at h2
  | cons c cs ih =>
    intro i h1 h2
    cases i with
    | zero => simp [waterfall]
    | succ i =>
      simp only [waterfall, List.getElem_cons_succ]
      exact ih _ i (by simpa [waterfall] using h1) (by simpa using h2)

/-- **Priority.** A claim paid short leaves nothing for any later claim. -/
theorem senior_first (P c : ℕ) (cs : List ℕ) (h : min P c < c) :
    waterfall (P - min P c) cs = List.replicate cs.length 0 := by
  have hP : P - min P c = 0 := by omega
  rw [hP]
  clear h hP
  induction cs with
  | nil => rfl
  | cons d ds ih => simp [waterfall, ih, List.replicate_succ]

/-- **Exhaustion.** Either every claim is paid in full or the pool is used up. -/
theorem exhaustion (P : ℕ) (cs : List ℕ) :
    (waterfall P cs).sum = cs.sum ∨ (waterfall P cs).sum = P := by
  rw [waterfall_sum]; omega

/-- **Aggregate loss conservation.** A loss `L` run through absorbers with capacities `caps`
splits into what they absorb and what is left uncovered, and the two add back to `L`. Loss is
reassigned, never removed. -/
theorem loss_conservation (L : ℕ) (caps : List ℕ) :
    (waterfall L caps).sum + (L - caps.sum) = L := by
  rw [waterfall_sum]; omega

/-- **The par-backing trilemma.** If assets are worth less than the par claims and no outside
absorber adds to them, some holder is paid below par. -/
theorem par_trilemma {ι : Type*} (s : Finset ι) (D pay : ι → ℝ) (A : ℝ)
    (hpay : ∑ i ∈ s, pay i ≤ A) (hshort : A < ∑ i ∈ s, D i) : ∃ i ∈ s, pay i < D i := by
  by_contra h
  push Not at h
  have := Finset.sum_le_sum h
  linarith

/-- **Investment accounts.** Paying at net asset value, pro rata to claims, pays out exactly the
assets. -/
theorem nav_total {ι : Type*} (s : Finset ι) (D : ι → ℝ) (A : ℝ) (hD : 0 < ∑ i ∈ s, D i) :
    ∑ i ∈ s, A * D i / ∑ j ∈ s, D j = A := by
  rw [← Finset.sum_div, ← Finset.mul_sum]; field_simp

/-- **Payment accounts.** With reserves at least the par claims, paying everyone at par is
feasible. -/
theorem reserved_par {ι : Type*} (s : Finset ι) (D : ι → ℝ) (R : ℝ) (hR : ∑ i ∈ s, D i ≤ R) :
    ∃ pay : ι → ℝ, (∀ i ∈ s, pay i = D i) ∧ ∑ i ∈ s, pay i ≤ R := ⟨D, fun _ _ => rfl, hR⟩

/-- Stage 502: a pool never pays more than it holds. -/
alias pool_bound_502 := ClaimsCycle.pay_le_pool
/-- Stage 502: a short pool pays pro rata. -/
alias pro_rata_502 := ClaimsCycle.pro_rata
/-- Stage 1033: a full run cannot be paid at net asset value. -/
alias full_run_1033 := ReserveExit.full_run_fails
/-- Stage 1033: short reserves give a run incentive. -/
alias run_incentive_1033 := ReserveExit.run_incentive

/-- Connect witness (Stage 1067): `waterfall_sum` at pool 5, claims `[3, 4]`:
the waterfall pays `[3, 2]`, totalling the pool. -/
theorem witness_waterfall_sum :
    waterfall 5 [3, 4] = [3, 2] ∧ (waterfall 5 [3, 4]).sum = 5 := by
  refine ⟨by decide, ?_⟩
  have h := waterfall_sum 5 [3, 4]
  norm_num at h ⊢
  exact h

/-- Connect NEGATIVE (Stage 1067): dropping the named hypothesis `hpay`
(total payment within assets) in `par_trilemma` breaks its conclusion in the
same two-holder model: paying `![10, 10]` against claims `![5, 5]` with
assets `0` leaves nobody below par. -/
theorem par_trilemma_NEGATIVE :
    ¬ ∃ i ∈ ({0, 1} : Finset (Fin 2)), (![10, 10] : Fin 2 → ℝ) i < ![5, 5] i := by
  rintro ⟨i, -, hi⟩
  fin_cases i <;> norm_num at hi

end FinancingClaims

#print axioms FinancingClaims.assign_keeps
#print axioms FinancingClaims.total_assign
#print axioms FinancingClaims.claims_total
#print axioms FinancingClaims.claims_source
#print axioms FinancingClaims.sale_zero_sum
#print axioms FinancingClaims.sale_gain_nonneg
#print axioms FinancingClaims.units_value
#print axioms FinancingClaims.issue_raises
#print axioms FinancingClaims.waterfall_length
#print axioms FinancingClaims.waterfall_sum
#print axioms FinancingClaims.waterfall_le
#print axioms FinancingClaims.senior_first
#print axioms FinancingClaims.exhaustion
#print axioms FinancingClaims.loss_conservation
#print axioms FinancingClaims.par_trilemma
#print axioms FinancingClaims.nav_total
#print axioms FinancingClaims.reserved_par
#print axioms FinancingClaims.pool_bound_502
#print axioms FinancingClaims.pro_rata_502
#print axioms FinancingClaims.full_run_1033
#print axioms FinancingClaims.run_incentive_1033
#print axioms FinancingClaims.witness_waterfall_sum
#print axioms FinancingClaims.par_trilemma_NEGATIVE
