import Mathlib

/-!
# Self-reproduction of a produced-capital ownership economy (Step D)

Step D of the self-reproducing ownership economy (Stages 872–877).

The economy has goods `G` and one process per good. Producing one unit of good `j` at date
`t + 1` uses the input bundle `A · j` (column `j` of a non-negative input-output matrix `A`) at
date `t` and `l j` units of labour. The only things given are the technology `(A, l)`, labour in
each period, and one initial stock of goods. Nothing else enters from outside.

**Proved.**
* `leontief_solution`: if `A` is productive (some positive bundle `xb` has `A xb < xb` in every
  good), then for every non-negative consumption bundle `c` there is a non-negative gross output
  `x` with `x = A x + c`. The proof builds `x` as the limit of the increasing iteration
  `u (n+1) = A u n + c` from `0`, bounded above by a multiple of `xb`.
* `reproduction_path`: with that `x` as the single initial stock, the economy reproduces itself
  forever. At every date the stock `x` is split into capital inputs `A x` and consumption `c`,
  labour `l · x` is used, and next period's output is again exactly `x`.
* `ownership_prices`: if `(1 + π) A` is productive by rows, there are non-negative prices with
  `p j = (1 + π) (p A) j + w l j`. Owners advance the inputs `(p A) j` and receive the residual
  `p j - w l j = (1 + π) (p A) j` after output is sold and workers are paid. The ownership return
  `π` is a residual claim on output, not a contracted payment, and the case `π = 0` gives the
  zero-surplus price system.
* `owner_receipt`: owners' receipt per unit equals `(1 + π)` times their advance, exactly.
* `no_reproduction`: the exact failure boundary. If some row vector `q` has
  `q A ≥ q` and `q · c > 0`, no non-negative `x` satisfies `x = A x + c`. In particular
  (`no_reproduction_one_good`) a one-good economy with `A = 1` cannot reproduce any positive
  consumption.

**Not claimed.** Household optimisation, funds, reserves and evidence are not part of this
module (Step B places them in the dynamic economy); this module is the physical and price core
of reproduction. Balanced growth at a positive rate and uniqueness of the stationary state are
not claimed.
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace SelfReproduction

variable {G : Type*} [Fintype G]

/-- The input bundle needed for gross output `x`: `(A x) g = ∑ j, A g j * x j`. -/
def mulVec (A : G → G → ℝ) (x : G → ℝ) : G → ℝ := fun g => ∑ j, A g j * x j

/-- Row vector times matrix: `(q A) j = ∑ g, q g * A g j`. -/
def vecMul (q : G → ℝ) (A : G → G → ℝ) : G → ℝ := fun j => ∑ g, q g * A g j

/-- `A` is productive: some strictly positive bundle is strictly more than its own inputs. -/
def Productive (A : G → G → ℝ) : Prop :=
  ∃ xb : G → ℝ, (∀ g, 0 < xb g) ∧ ∀ g, mulVec A xb g < xb g

theorem mulVec_mono {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) {x y : G → ℝ}
    (hxy : ∀ g, x g ≤ y g) (g : G) : mulVec A x g ≤ mulVec A y g :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (hA g j)

theorem mulVec_smul (A : G → G → ℝ) (s : ℝ) (x : G → ℝ) (g : G) :
    mulVec A (fun j => s * x j) g = s * mulVec A x g := by
  unfold mulVec
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The increasing iteration `u 0 = 0`, `u (n+1) = A u n + c`. -/
def iter (A : G → G → ℝ) (c : G → ℝ) : ℕ → G → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun g => mulVec A (iter A c n) g + c g

/-- **Leontief solution.** A productive non-negative technology can reproduce any non-negative
consumption: there is `x ≥ 0` with `x = A x + c`. -/
theorem leontief_solution {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {c : G → ℝ} (hc : ∀ g, 0 ≤ c g) :
    ∃ x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g := by
  obtain ⟨xb, hxb, hAxb⟩ := hP
  classical
  -- a scale `s` with `c ≤ s (xb - A xb)`
  have hgap : ∀ g, 0 < xb g - mulVec A xb g := fun g => sub_pos.mpr (hAxb g)
  let s : ℝ := ∑ g, c g / (xb g - mulVec A xb g)
  have hs : ∀ g, c g ≤ s * (xb g - mulVec A xb g) := fun g => by
    have h1 : c g / (xb g - mulVec A xb g) ≤ s :=
      Finset.single_le_sum (f := fun g => c g / (xb g - mulVec A xb g))
        (fun g _ => div_nonneg (hc g) (hgap g).le) (Finset.mem_univ g)
    have h2 := mul_le_mul_of_nonneg_right h1 (hgap g).le
    rwa [div_mul_cancel₀ _ (hgap g).ne'] at h2
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun g _ => div_nonneg (hc g) (hgap g).le
  let u := iter A c
  -- monotone in `n`, coordinatewise
  have hstep : ∀ n g, u n g ≤ u (n + 1) g := by
    intro n
    induction n with
    | zero =>
      intro g
      show (0 : ℝ) ≤ mulVec A (fun _ => 0) g + c g
      simp [mulVec, hc g]
    | succ m ih =>
      intro g
      show mulVec A (u m) g + c g ≤ mulVec A (u (m + 1)) g + c g
      linarith [mulVec_mono hA ih g]
  have hmono : ∀ g, Monotone (fun n => u n g) := fun g =>
    monotone_nat_of_le_succ fun n => hstep n g
  have hnn : ∀ n g, 0 ≤ u n g := fun n g => by
    have := hmono g (Nat.zero_le n)
    simpa [u, iter] using this
  -- bounded by `s xb`
  have hbd : ∀ n g, u n g ≤ s * xb g := by
    intro n
    induction n with
    | zero => intro g; simp only [u, iter]; exact mul_nonneg hs0 (hxb g).le
    | succ m ih =>
      intro g
      show mulVec A (u m) g + c g ≤ s * xb g
      have h1 := mulVec_mono hA ih g
      rw [mulVec_smul] at h1
      have h2 := hs g
      nlinarith
  -- coordinatewise limits
  have hlim : ∀ g, Tendsto (fun n => u n g) atTop (𝓝 (⨆ n, u n g)) := fun g =>
    tendsto_atTop_ciSup (hmono g) ⟨s * xb g, by rintro _ ⟨n, rfl⟩; exact hbd n g⟩
  let x : G → ℝ := fun g => ⨆ n, u n g
  refine ⟨x, fun g => ge_of_tendsto' (hlim g) fun n => hnn n g, fun g => ?_⟩
  have hsucc : Tendsto (fun n => u (n + 1) g) atTop (𝓝 (x g)) :=
    (hlim g).comp (tendsto_add_atTop_nat 1)
  have hrhs : Tendsto (fun n => mulVec A (u n) g + c g) atTop (𝓝 (mulVec A x g + c g)) := by
    unfold mulVec
    refine Tendsto.add (tendsto_finsetSum _ fun j _ => (hlim j).const_mul (A g j)) tendsto_const_nhds
  exact tendsto_nhds_unique hsucc hrhs

/-- **Self-reproduction.** Starting from the single initial stock `x`, at every date the stock is
split into capital inputs `A x` and consumption `c`, labour `l · x` is used, and the next stock
is again `x`. The path is feasible at every date forever. -/
theorem reproduction_path {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {c : G → ℝ} (hc : ∀ g, 0 ≤ c g) (l : G → ℝ) :
    ∃ x : G → ℝ, (∀ g, 0 ≤ x g) ∧
      let stock : ℕ → G → ℝ := fun _ => x
      let input : ℕ → G → ℝ := fun _ => mulVec A x
      let labour : ℕ → ℝ := fun _ => ∑ j, l j * x j
      (∀ t g, input t g + c g = stock t g) ∧
      (∀ t, stock (t + 1) = x) ∧
      (∀ t g, 0 ≤ input t g) ∧
      (∀ t, labour t = ∑ j, l j * x j) := by
  obtain ⟨x, hx0, hx⟩ := leontief_solution hA hP hc
  refine ⟨x, hx0, fun t g => (hx g).symm, fun t => rfl, fun t g => ?_, fun t => rfl⟩
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hA g j) (hx0 j)

/-- **Ownership prices.** If `(1 + π) A` is productive by rows, there are non-negative prices with
`p j = (1 + π) (p A) j + w l j` for every good. -/
theorem ownership_prices {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) {π : ℝ} (hπ : 0 ≤ π)
    (hP : Productive (fun j g => (1 + π) * A g j))
    {w : ℝ} (hw : 0 ≤ w) {l : G → ℝ} (hl : ∀ j, 0 ≤ l j) :
    ∃ p : G → ℝ, (∀ j, 0 ≤ p j) ∧ ∀ j, p j = (1 + π) * vecMul p A j + w * l j := by
  have hB : ∀ j g, 0 ≤ (1 + π) * A g j := fun j g => mul_nonneg (by linarith) (hA g j)
  obtain ⟨p, hp0, hp⟩ := leontief_solution hB hP (c := fun j => w * l j)
    (fun j => mul_nonneg hw (hl j))
  refine ⟨p, hp0, fun j => ?_⟩
  rw [hp j]
  unfold mulVec vecMul
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun g _ => by ring

/-- **Owners' receipt.** At these prices the owners of process `j` advance the inputs `(p A) j`
and receive the residual `p j - w l j` after workers are paid, which is exactly `(1 + π)` times
their advance. -/
theorem owner_receipt {A : G → G → ℝ} {π w : ℝ} {l p : G → ℝ}
    (hp : ∀ j, p j = (1 + π) * vecMul p A j + w * l j) (j : G) :
    p j - w * l j = (1 + π) * vecMul p A j := by
  rw [hp j]; ring

/-- **Failure boundary.** If a row vector `q` has `q A ≥ q` and `q · c > 0`, then no
non-negative gross output reproduces `c`. -/
theorem no_reproduction {A : G → G → ℝ} {q c : G → ℝ}
    (hqA : ∀ j, q j ≤ vecMul q A j) (hqc : 0 < ∑ g, q g * c g) :
    ¬ ∃ x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g := by
  rintro ⟨x, hx0, hx⟩
  have h1 : ∑ g, q g * x g = ∑ g, q g * mulVec A x g + ∑ g, q g * c g := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by rw [hx g]; ring
  have h2 : ∑ g, q g * mulVec A x g = ∑ j, vecMul q A j * x j := by
    unfold mulVec vecMul
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun g _ => by ring
  have h3 : ∑ j, q j * x j ≤ ∑ j, vecMul q A j * x j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hqA j) (hx0 j)
  linarith

/-- One good with `A = 1` (each unit of input returns one unit) cannot reproduce any positive
consumption. -/
theorem no_reproduction_one_good {c : ℝ} (hc : 0 < c) :
    ¬ ∃ x : Unit → ℝ, (∀ g, 0 ≤ x g) ∧
      ∀ g, x g = mulVec (fun _ _ => (1 : ℝ)) x g + c := by
  have := no_reproduction (G := Unit) (A := fun _ _ => (1 : ℝ)) (q := fun _ => 1)
    (c := fun _ => c) (fun j => by simp [vecMul]) (by simpa using hc)
  simpa using this

/-- A productive one-good economy (`A = a < 1`) reproduces consumption `c` with stock
`x = c / (1 - a)`. -/
theorem one_good_stock {a c : ℝ} (ha : a < 1) :
    c / (1 - a) = a * (c / (1 - a)) + c := by
  have h : (1 - a) ≠ 0 := by linarith
  field_simp
  ring


/-- Batch H witness and composition: one good with input coefficient
`1 / 2` and unit consumption. `leontief_solution` and
`reproduction_path` are applied, and `ownership_prices` is applied
with zero markup, unit wage and unit labour. -/
theorem reproduction_witness_composition :
    (∃ x : Unit → ℝ, (∀ g, 0 ≤ x g) ∧
      ∀ g, x g = mulVec (fun _ _ => (1 / 2 : ℝ)) x g + 1) ∧
    (∃ p : Unit → ℝ, (∀ j, 0 ≤ p j) ∧
      ∀ j, p j = (1 + 0) * vecMul p (fun _ _ => (1 / 2 : ℝ)) j + 1 * 1) := by
  have hprod : Productive (fun _ _ : Unit => (1 / 2 : ℝ)) := by
    refine ⟨fun _ => 1, fun _ => one_pos, fun g => ?_⟩
    unfold mulVec
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit,
      nsmul_eq_mul, Nat.cast_one, one_mul]
    norm_num
  constructor
  · obtain ⟨x, hx0, hx⟩ := leontief_solution (fun _ _ => by norm_num)
      hprod (c := fun _ : Unit => 1) (fun _ => zero_le_one)
    exact ⟨x, hx0, fun g => by simpa using hx g⟩
  · have hprod' : Productive (fun j g : Unit => (1 + (0 : ℝ)) *
        (fun _ _ : Unit => (1 / 2 : ℝ)) g j) := by
      simpa using hprod
    obtain ⟨p, hp0, hp⟩ := ownership_prices (fun _ _ => by norm_num)
      (π := 0) le_rfl hprod' (w := 1) zero_le_one
      (l := fun _ : Unit => 1) (fun _ => zero_le_one)
    exact ⟨p, hp0, fun j => by simpa using hp j⟩

/-- Batch H NEGATIVE: dropping productivity in the same one-good
model, coefficient `1` cannot reproduce unit consumption. This names
the existing boundary theorem as the stage NEGATIVE. -/
theorem unit_coefficient_no_reproduction_NEGATIVE :
    ¬ ∃ x : Unit → ℝ, (∀ g, 0 ≤ x g) ∧
      ∀ g, x g = mulVec (fun _ _ => (1 : ℝ)) x g + 1 :=
  no_reproduction_one_good one_pos

#print axioms SelfReproduction.reproduction_witness_composition
#print axioms SelfReproduction.unit_coefficient_no_reproduction_NEGATIVE

end SelfReproduction

#print axioms SelfReproduction.leontief_solution
#print axioms SelfReproduction.reproduction_path
#print axioms SelfReproduction.ownership_prices
#print axioms SelfReproduction.owner_receipt
#print axioms SelfReproduction.no_reproduction
#print axioms SelfReproduction.no_reproduction_one_good
#print axioms SelfReproduction.one_good_stock
