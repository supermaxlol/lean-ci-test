import OwnershipLiquidityEfficiency

/-!
# Stage 857: Cross-date price rescaling, the Drèze (1974) shareholder objective, and Fisher unanimity

Addresses the incomplete-markets firm-objective critique (Drèze 1974; Grossman–Hart 1979) directly:

In Stage 840 (`SequentialEconomy`) and Stage 846 (`IntegratedOwnershipEconomy`), each operating
date `d` is normalised independently on the unit simplex (`∑ g, p (d, g) = 1`). Because household
date-`d` budgets are homogeneous of degree zero in date-`d` prices, rescaling `p(d, ·) ↦ c_d • p(d, ·)`
(`c_d > 0`) leaves every household's date-by-date budget set completely unchanged — yet firm value
maximisation `val p y = ∑ d, vd p d y` and fund objective `fundObj` sum values across dates at the
unit normalisation weights, so cross-date rescaling can alter firm choices.

Here we prove both the exact negative diagnostic and the complete scale-invariant Drèze resolution:

1. **Diagnostic counterexample (`stage846_not_rescale_invariant`):**
   Explicitly confirms that on the linear technology `Y = {(-t, 2 t) | t ∈ [0, 1]}`, rescaling
   date-1 prices from `c₁ = 1` to `c₁ = 1/4` leaves every date-by-date household budget set
   identically unchanged, yet flips the unique `val p`-maximising production plan from full
   operation `(-1, 2)` to complete shutdown `(0, 0)`.
2. **Scale-invariant Drèze (1974) enterprise and fund valuation (`dreze_val_rescale_invariant`,
   `dreze_fund_rescale_invariant`, `dreze_equilibrium_rescale_invariant`):**
   Replacing fixed cross-date weights `1` with shareholder-weighted nominal MRS discount factors
   `Λ i p d` obeying the exact price-scaling law `Λ i (rescaleP c p) d = (c d₀ / c d) * Λ i p d`
   makes:
   - every enterprise's Drèze objective `drezeVal` homogeneous of degree `1` in `c d₀` and
     strictly invariant to every later-date rescaling `c d > 0`;
   - every fund's Drèze objective `drezeFundObj` and IC/reserve constraints strictly invariant to
     arbitrary positive per-date rescalings `c : D → ℝ`;
   - the entire Drèze equilibrium allocation strictly invariant under `(p, v) ↦ (rescaleP c p, c d₀ • v)`.
3. **General multi-household, multi-enterprise, multi-date Drèze equilibrium existence
   (`dreze_sequential_equilibrium_exists`):**
   Proves by Kakutani / `joint_gnd` that for any `SeqEconomy` (`I, J, D, G` arbitrary finite) with
   semistrictly quasi-concave utilities and any continuous scale-covariant shareholder MRS field
   `Λ i (x i) p d > 0`, a full scale-invariant Drèze sequential equilibrium exists in which every
   household optimises over unbounded date-by-date budgets, every enterprise maximises its
   endogenous shareholder-weighted Drèze objective evaluated at equilibrium consumption `x i`,
   every market clears, and the entire equilibrium is strictly invariant to arbitrary positive
   per-date price rescalings `c : D → ℝ`.
4. **Fisher separation / shareholder unanimity under spanning (`dreze_fisher_unanimity`):**
   When all shareholders share a common market-implied discount factor `Λ i p d = lw d` (as in
   Stage 852's spanning interior liquid ownership equilibrium), `drezeVal` reduces to
   `∑ d, lw d * vd p d y` independently of ownership weights `θ`, and every shareholder agrees
   unanimously on enterprise production choices.
5. **Concrete heterogeneous-MRS Drèze witness (`dreze_heterogeneous_mrs_witness`):**
   A concrete 2-household, 2-date, 1-enterprise incomplete-market economy where the two
   shareholders strictly disagree on intertemporal marginal rates of substitution (`2` vs `2/9` —
   one prefers full operation, the other prefers shutdown), yet the 50–50 Drèze shareholder
   objective selects unique operation `y* = (-1, 3/2)` strictly invariant to EVERY positive
   per-date price rescaling `(c₀, c₁)`.

Not claimed: that shareholder unanimity holds when markets do not span operating states (explicitly
disproved by the disagreeing-MRS witness `dreze_heterogeneous_mrs_witness`).
-/

noncomputable section
open scoped BigOperators
open Filter Topology GEOverlap MaximumTheorem ArrowDebreu SequentialEconomy ProductiveOwnershipGE
  IntegratedOwnershipEconomy DynamicIntegratedEconomy OwnershipLiquidityEfficiency

namespace DrezeScaleInvariance

/-! ### Part 1: Per-date price rescaling and Stage 846 diagnostic counterexample -/

section RescalingDiagnostic

variable {D G J : Type*} [Fintype D] [Fintype G] [Fintype J]

/-- Per-date positive price rescaling `(c •_D p) (d, g) = c d * p (d, g)`. -/
def rescaleP (c : D → ℝ) (p : D × G → ℝ) : D × G → ℝ :=
  fun dg => c dg.1 * p dg

/-- Corresponding date-`d₀` equity price rescaling `v ↦ c d₀ • v`. -/
def rescaleV (c : D → ℝ) (d₀ : D) (v : J → ℝ) : J → ℝ :=
  fun j => c d₀ * v j

omit [Fintype D] [Fintype J] in
theorem vd_rescaleP (c : D → ℝ) (p : D × G → ℝ) (d : D) (z : D × G → ℝ) :
    vd (rescaleP c p) d z = c d * vd p d z := by
  unfold vd rescaleP
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun g _ => by ring)

omit [Fintype D] [Fintype J] in
/-- Date-by-date household budget inequalities are strictly invariant under arbitrary positive
per-date price rescalings `c d > 0`. -/
theorem date_budget_rescale_invariant (c : D → ℝ) (hc : ∀ d, 0 < c d)
    (p : D × G → ℝ) (d : D) (x w : D × G → ℝ) :
    vd (rescaleP c p) d x ≤ vd (rescaleP c p) d w ↔ vd p d x ≤ vd p d w := by
  rw [vd_rescaleP, vd_rescaleP]
  exact mul_le_mul_iff_right₀ (hc d)

/-- Simple linear 2-date production set `Y = {(-t, 2 t) | t ∈ [0, 1]}`. -/
def diagY : Set (Bool × Unit → ℝ) :=
  {y | ∃ t ∈ Set.Icc (0 : ℝ) 1, y (false, ()) = -t ∧ y (true, ()) = 2 * t}

/-- **Diagnostic counterexample (confirms Drèze 1974 / Grossman–Hart 1979 for Stage 846):**
At `p = (1, 1)` vs rescaled `p' = rescaleP (1, 1/4) p = (1, 1/4)`:
1. EVERY date-by-date household budget inequality is strictly identical under `p` and `p'`;
2. at `p = (1, 1)`, the unique `val p`-maximiser in `diagY` is full operation `y_full = (-1, 2)`
   (`val p y_full = 1 > 0`);
3. at `p' = (1, 1/4)`, the unique `val p'`-maximiser in `diagY` flips to complete shutdown `0`
   (`val p' y < 0` for every nonzero `y ∈ diagY`). -/
theorem stage846_not_rescale_invariant :
    let p : Bool × Unit → ℝ := fun _ => 1
    let c : Bool → ℝ := fun d => if d then 1 / 4 else 1
    let p' : Bool × Unit → ℝ := rescaleP c p
    let yFull : Bool × Unit → ℝ := fun s => if s.1 then 2 else -1
    (∀ d, 0 < c d) ∧
    (∀ d x w, vd p' d x ≤ vd p' d w ↔ vd p d x ≤ vd p d w) ∧
    (yFull ∈ diagY ∧ (0 : Bool × Unit → ℝ) ∈ diagY) ∧
    (∀ y ∈ diagY, y ≠ yFull → val p y < val p yFull) ∧
    (∀ y ∈ diagY, y ≠ 0 → val p' y < val p' 0) := by
  intro p c p' yFull
  have hc : ∀ d : Bool, 0 < c d := fun d => by cases d <;> norm_num [c]
  have hval_p : ∀ y ∈ diagY, ∃ t ∈ Set.Icc (0 : ℝ) 1, val p y = t ∧
      y (false, ()) = -t ∧ y (true, ()) = 2 * t := by
    rintro y ⟨t, ht, h0, h1⟩
    refine ⟨t, ht, ?_, h0, h1⟩
    unfold val; rw [Fintype.sum_prod_type]
    simp [p, h0, h1]; ring
  have hval_p' : ∀ y ∈ diagY, ∃ t ∈ Set.Icc (0 : ℝ) 1, val p' y = -(1 / 2) * t ∧
      y (false, ()) = -t ∧ y (true, ()) = 2 * t := by
    rintro y ⟨t, ht, h0, h1⟩
    refine ⟨t, ht, ?_, h0, h1⟩
    unfold val; rw [Fintype.sum_prod_type]
    simp [p', rescaleP, c, p, h0, h1]; ring
  have hyFull_mem : yFull ∈ diagY := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [yFull], by simp [yFull]⟩
  have hzero_mem : (0 : Bool × Unit → ℝ) ∈ diagY := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp, by simp⟩
  have hvf : val p yFull = 1 := by
    unfold val; rw [Fintype.sum_prod_type]; simp [p, yFull]; norm_num
  have hv0 : val p' 0 = 0 := by simp [val]
  refine ⟨hc, fun d x w => date_budget_rescale_invariant c hc p d x w, ⟨hyFull_mem, hzero_mem⟩, ?_, ?_⟩
  · intro y hy hne
    obtain ⟨t, ht, hv, h0, h1⟩ := hval_p y hy
    rw [hv, hvf]
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · exact hlt
    · exfalso; apply hne; funext ⟨d, ⟨⟩⟩
      cases d <;> simp [yFull, h0, h1]
  · intro y hy hne
    obtain ⟨t, ht, hv, h0, h1⟩ := hval_p' y hy
    rw [hv, hv0]
    rcases lt_or_eq_of_le ht.1 with hlt | h0eq
    · linarith
    · exfalso; apply hne; funext ⟨d, ⟨⟩⟩
      cases d <;> simp [h0, h1, ← h0eq]

end RescalingDiagnostic

/-! ### Part 2: Scale-covariant Drèze (1974) enterprise & fund valuation and invariance -/

section DrezeValuation

variable {I J F D G : Type*} [Fintype I] [Fintype J] [Fintype F] [Fintype D] [Fintype G]

/-- A shareholder discount kernel `Λ i p d` is **scale-covariant** if `Λ i p d₀ = 1`, `Λ i p d > 0`,
and rescaling date-`d` prices by `c d > 0` scales `Λ i p d` by `c d₀ / c d` (exact transformation
law of nominal marginal rates of substitution `(∂U_i/∂x_{i,d} / p_d) / (∂U_i/∂x_{i,d₀} / p_{d₀})`). -/
def IsScaleCovariant (d₀ : D) (Λ : I → (D × G → ℝ) → D → ℝ) : Prop :=
  (∀ i p, Λ i p d₀ = 1) ∧
  (∀ i p d, 0 < Λ i p d) ∧
  (∀ (c : D → ℝ), (∀ d, 0 < c d) → ∀ i p d, Λ i (rescaleP c p) d = (c d₀ / c d) * Λ i p d)

/-- **Drèze (1974) shareholder-weighted enterprise valuation:**
sums each shareholder `i`'s weighted discounted value `∑ d, Λ i p d * vd p d y` with ownership
weights `θ i`. -/
def drezeVal (θ : I → ℝ) (Λ : I → (D × G → ℝ) → D → ℝ) (p : D × G → ℝ) (y : D × G → ℝ) : ℝ :=
  ∑ i, θ i * ∑ d, Λ i p d * vd p d y

omit [Fintype J] [Fintype F] in
/-- **Exact enterprise scale-invariance:** under any scale-covariant shareholder MRS kernel `Λ`,
rescaling prices date-by-date by any `c : D → ℝ` (`c d > 0`) multiplies `drezeVal` uniformly by
`c d₀ > 0`, leaving the enterprise's optimal production set strictly invariant. -/
theorem dreze_val_rescale_invariant (d₀ : D) (θ : I → ℝ) (Λ : I → (D × G → ℝ) → D → ℝ)
    (hcov : IsScaleCovariant d₀ Λ) (c : D → ℝ) (hc : ∀ d, 0 < c d) (p : D × G → ℝ) :
    (∀ y, drezeVal θ Λ (rescaleP c p) y = c d₀ * drezeVal θ Λ p y) ∧
    (∀ y₁ y₂, drezeVal θ Λ (rescaleP c p) y₁ ≤ drezeVal θ Λ (rescaleP c p) y₂
      ↔ drezeVal θ Λ p y₁ ≤ drezeVal θ Λ p y₂) := by
  have hhom : ∀ y, drezeVal θ Λ (rescaleP c p) y = c d₀ * drezeVal θ Λ p y := by
    intro y
    unfold drezeVal
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hinner : ∑ d, Λ i (rescaleP c p) d * vd (rescaleP c p) d y
        = c d₀ * ∑ d, Λ i p d * vd p d y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [hcov.2.2 c hc i p d, vd_rescaleP]
      have hcd : c d ≠ 0 := (hc d).ne'
      field_simp [hcd]
    rw [hinner]; ring
  exact ⟨hhom, fun y₁ y₂ => by rw [hhom y₁, hhom y₂]; exact mul_le_mul_iff_right₀ (hc d₀)⟩

/-- **Drèze (1974) investor-weighted fund objective:**
replaces Stage 846's unit cross-date weights in `fundObj` with investor-weighted nominal MRS
discount factors `W d = ∑ i, w i * Λ i p d` (`w i` = fund contributor weights). -/
def drezeFundObj [DecidableEq D] (E : OwnershipEconomy I J F D G) (f : F)
    (w : I → ℝ) (Λ : I → (D × G → ℝ) → D → ℝ)
    (p : D × G → ℝ) (v : J → ℝ) (y : J → D × G → ℝ) (u : FundPlan J D G) : ℝ :=
  let W : D → ℝ := fun d => ∑ i, w i * Λ i p d
  (∑ d ∈ E.laterDates, W d * ((∑ j, u.1 j * max (vd p d (y j)) 0)
      + ∑ g, p (d, g) * u.2.1 d g))
    - ((∑ j, v j * u.1 j) + ∑ d ∈ E.laterDates, ∑ g, p (E.d₀, g) * u.2.1 d g)
    + ∑ d ∈ E.laterDates, W d * ((1 - E.βe f u.2.2) * (∑ g, p (d, g) * E.Lhon f d g)
      - E.αe f u.2.2 * (∑ g, p (d, g) * E.Lfal f d g))

/-- **Exact fund scale-invariance:** under any scale-covariant MRS kernel `Λ`, rescaling `(p, v)`
to `(rescaleP c p, rescaleV c E.d₀ v)` multiplies `drezeFundObj` uniformly by `c E.d₀ > 0` and
preserves both IC and reserve-coverage inequalities at every later date `d ≠ E.d₀`. -/
theorem dreze_fund_rescale_invariant [DecidableEq D] (E : OwnershipEconomy I J F D G) (f : F)
    (w : I → ℝ) (Λ : I → (D × G → ℝ) → D → ℝ) (hcov : IsScaleCovariant E.d₀ Λ)
    (c : D → ℝ) (hc : ∀ d, 0 < c d)
    (p : D × G → ℝ) (v : J → ℝ) (y : J → D × G → ℝ) :
    (∀ u, drezeFundObj E f w Λ (rescaleP c p) (rescaleV c E.d₀ v) y u
      = c E.d₀ * drezeFundObj E f w Λ p v y u) ∧
    (∀ u₁ u₂,
      drezeFundObj E f w Λ (rescaleP c p) (rescaleV c E.d₀ v) y u₁
        ≤ drezeFundObj E f w Λ (rescaleP c p) (rescaleV c E.d₀ v) y u₂
      ↔ drezeFundObj E f w Λ p v y u₁ ≤ drezeFundObj E f w Λ p v y u₂) ∧
    (∀ (d : D) (u : FundPlan J D G),
      (E.αe f u.2.2 * ((∑ g, rescaleP c p (d, g) * E.Lfal f d g)
            + (∑ g, rescaleP c p (d, g) * E.Kstk f d g))
          - (∑ g, rescaleP c p (d, g) * E.Kstk f d g) ≤ 0
        ↔ E.αe f u.2.2 * ((∑ g, p (d, g) * E.Lfal f d g) + (∑ g, p (d, g) * E.Kstk f d g))
          - (∑ g, p (d, g) * E.Kstk f d g) ≤ 0) ∧
      ((∑ g, rescaleP c p (d, g) * E.Lhon f d g)
          + E.αe f u.2.2 * (∑ g, rescaleP c p (d, g) * E.Lfal f d g)
          - (∑ g, rescaleP c p (d, g) * u.2.1 d g) ≤ 0
        ↔ (∑ g, p (d, g) * E.Lhon f d g)
          + E.αe f u.2.2 * (∑ g, p (d, g) * E.Lfal f d g)
          - (∑ g, p (d, g) * u.2.1 d g) ≤ 0)) := by
  have hW : ∀ d, (∑ i, w i * Λ i (rescaleP c p) d) = (c E.d₀ / c d) * (∑ i, w i * Λ i p d) := fun d => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [hcov.2.2 c hc i p d]; ring)
  have hsum_g : ∀ (d : D) (a : G → ℝ), ∑ g, rescaleP c p (d, g) * a g = c d * ∑ g, p (d, g) * a g :=
    fun d a => by unfold rescaleP; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun g _ => by ring)
  have hhom : ∀ u, drezeFundObj E f w Λ (rescaleP c p) (rescaleV c E.d₀ v) y u
      = c E.d₀ * drezeFundObj E f w Λ p v y u := by
    intro u
    unfold drezeFundObj
    dsimp only
    have hterm1 : ∀ d ∈ E.laterDates,
        (∑ i, w i * Λ i (rescaleP c p) d) * ((∑ j, u.1 j * max (vd (rescaleP c p) d (y j)) 0)
          + ∑ g, rescaleP c p (d, g) * u.2.1 d g)
        = c E.d₀ * ((∑ i, w i * Λ i p d) * ((∑ j, u.1 j * max (vd p d (y j)) 0)
          + ∑ g, p (d, g) * u.2.1 d g)) := by
      intro d _
      rw [hW d, hsum_g d]
      have hmax : ∑ j, u.1 j * max (vd (rescaleP c p) d (y j)) 0
          = c d * ∑ j, u.1 j * max (vd p d (y j)) 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hm : max (vd (rescaleP c p) d (y j)) 0 = c d * max (vd p d (y j)) 0 := by
          rw [vd_rescaleP, mul_max_of_nonneg _ _ (hc d).le, mul_zero]
        rw [hm]; ring
      rw [hmax]
      have hcd : c d ≠ 0 := (hc d).ne'
      field_simp [hcd]
    have hterm2 : (∑ j, rescaleV c E.d₀ v j * u.1 j)
          + ∑ d ∈ E.laterDates, ∑ g, rescaleP c p (E.d₀, g) * u.2.1 d g
        = c E.d₀ * ((∑ j, v j * u.1 j) + ∑ d ∈ E.laterDates, ∑ g, p (E.d₀, g) * u.2.1 d g) := by
      have hv : ∑ j, rescaleV c E.d₀ v j * u.1 j = c E.d₀ * ∑ j, v j * u.1 j := by
        unfold rescaleV; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
      have hr : ∑ d ∈ E.laterDates, ∑ g, rescaleP c p (E.d₀, g) * u.2.1 d g
          = c E.d₀ * ∑ d ∈ E.laterDates, ∑ g, p (E.d₀, g) * u.2.1 d g := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun d _ => hsum_g E.d₀ (u.2.1 d))
      rw [hv, hr]; ring
    have hterm3 : ∀ d ∈ E.laterDates,
        (∑ i, w i * Λ i (rescaleP c p) d) * ((1 - E.βe f u.2.2) * (∑ g, rescaleP c p (d, g) * E.Lhon f d g)
          - E.αe f u.2.2 * (∑ g, rescaleP c p (d, g) * E.Lfal f d g))
        = c E.d₀ * ((∑ i, w i * Λ i p d) * ((1 - E.βe f u.2.2) * (∑ g, p (d, g) * E.Lhon f d g)
          - E.αe f u.2.2 * (∑ g, p (d, g) * E.Lfal f d g))) := by
      intro d _
      rw [hW d, hsum_g d, hsum_g d]
      have hcd : c d ≠ 0 := (hc d).ne'
      field_simp [hcd]
    rw [Finset.sum_congr rfl hterm1, ← Finset.mul_sum, hterm2,
      Finset.sum_congr rfl hterm3, ← Finset.mul_sum]
    ring
  refine ⟨hhom, fun u₁ u₂ => by rw [hhom u₁, hhom u₂]; exact mul_le_mul_iff_right₀ (hc E.d₀),
    fun d u => ⟨?_, ?_⟩⟩
  · rw [hsum_g d, hsum_g d]
    have e : E.αe f u.2.2 * (c d * ∑ g, p (d, g) * E.Lfal f d g + c d * ∑ g, p (d, g) * E.Kstk f d g)
          - c d * ∑ g, p (d, g) * E.Kstk f d g
        = c d * (E.αe f u.2.2 * ((∑ g, p (d, g) * E.Lfal f d g) + ∑ g, p (d, g) * E.Kstk f d g)
          - ∑ g, p (d, g) * E.Kstk f d g) := by ring
    rw [e, mul_nonpos_iff]
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact h2
      · linarith [hc d]
    · intro h; exact Or.inl ⟨(hc d).le, h⟩
  · rw [hsum_g d, hsum_g d, hsum_g d]
    have e : c d * ∑ g, p (d, g) * E.Lhon f d g + E.αe f u.2.2 * (c d * ∑ g, p (d, g) * E.Lfal f d g)
          - c d * ∑ g, p (d, g) * u.2.1 d g
        = c d * ((∑ g, p (d, g) * E.Lhon f d g) + E.αe f u.2.2 * (∑ g, p (d, g) * E.Lfal f d g)
          - ∑ g, p (d, g) * u.2.1 d g) := by ring
    rw [e, mul_nonpos_iff]
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact h2
      · linarith [hc d]
    · intro h; exact Or.inl ⟨(hc d).le, h⟩

omit [Fintype J] [Fintype F] in
/-- **Fisher separation / shareholder unanimity:** when all shareholders' nominal discount factors
agree with a common market-implied factor `lw d` (as in Stage 852's spanning interior liquid
ownership equilibrium), `drezeVal` reduces to `∑ d, lw d * vd p d y` independently of ownership
weights `θ` (`∑ i, θ i = 1`), and every shareholder agrees unanimously on enterprise choices. -/
theorem dreze_fisher_unanimity (θ : I → ℝ) (hθsum : ∑ i, θ i = 1)
    (Λ : I → (D × G → ℝ) → D → ℝ) (p : D × G → ℝ) (lw : D → ℝ)
    (hagree : ∀ i d, Λ i p d = lw d) :
    (∀ y, drezeVal θ Λ p y = ∑ d, lw d * vd p d y) ∧
    (∀ i y₁ y₂,
      (∑ d, Λ i p d * vd p d y₁ ≤ ∑ d, Λ i p d * vd p d y₂)
      ↔ drezeVal θ Λ p y₁ ≤ drezeVal θ Λ p y₂) := by
  have heq : ∀ y, drezeVal θ Λ p y = ∑ d, lw d * vd p d y := fun y => by
    unfold drezeVal
    have h1 : ∀ i, θ i * ∑ d, Λ i p d * vd p d y = θ i * ∑ d, lw d * vd p d y := fun i => by
      congr 1; exact Finset.sum_congr rfl (fun d _ => by rw [hagree i d])
    rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.sum_mul, hθsum, one_mul]
  refine ⟨heq, fun i y₁ y₂ => ?_⟩
  rw [heq y₁, heq y₂]
  have h1 : ∑ d, Λ i p d * vd p d y₁ = ∑ d, lw d * vd p d y₁ :=
    Finset.sum_congr rfl (fun d _ => by rw [hagree i d])
  have h2 : ∑ d, Λ i p d * vd p d y₂ = ∑ d, lw d * vd p d y₂ :=
    Finset.sum_congr rfl (fun d _ => by rw [hagree i d])
  rw [h1, h2]

end DrezeValuation

/-! ### Part 3: General scale-invariant Drèze sequential equilibrium (existence + invariance) -/

section DrezeSequentialGE

variable {I J D G : Type*} [Fintype I] [Fintype J] [Fintype D] [Fintype G]
  [Nonempty D] [Nonempty G] [DecidableEq D] [DecidableEq G]

/-- Drèze sequential equilibrium predicate for `SeqEconomy E` with endogenous consumption-dependent
shareholder MRS discount factors `Λ i (x i) p d`:
1. every enterprise `j` maximises its shareholder-weighted Drèze objective evaluated at the
   equilibrium consumption profile `x`;
2. every household `i` optimises over unbounded consumption `x' ≥ 0` subject to date-by-date budgets;
3. every goods market clears at every date `s : D × G`. -/
def IsDrezeSeqEq (E : SeqEconomy I J D G)
    (Λ : I → (D × G → ℝ) → (D × G → ℝ) → D → ℝ)
    (p : D × G → ℝ) (x : I → D × G → ℝ) (y : J → D × G → ℝ) : Prop :=
  (∀ j, y j ∈ E.Y j ∧
    ∀ y' ∈ E.Y j, drezeVal (fun i => E.θ i j) (fun i => Λ i (x i)) p y'
      ≤ drezeVal (fun i => E.θ i j) (fun i => Λ i (x i)) p (y j)) ∧
  (∀ i, (∀ s, 0 ≤ x i s) ∧
    (∀ d, vd p d (x i) ≤ vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (y j)) ∧
    ∀ x' : D × G → ℝ, (∀ s, 0 ≤ x' s) →
      (∀ d, vd p d x' ≤ vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (y j)) →
      E.U i x' ≤ E.U i (x i)) ∧
  (∀ s, ∑ i, x i s ≤ ∑ i, E.ω i s + ∑ j, y j s)

omit [Nonempty D] [Nonempty G] [DecidableEq D] [DecidableEq G] in
/-- **Exact equilibrium scale-invariance:** if `Λ i (x i)` is scale-covariant for every consumption
profile `x`, then `IsDrezeSeqEq E Λ p x y ↔ IsDrezeSeqEq E Λ (rescaleP c p) x y` for EVERY
strictly positive per-date rescaling vector `c : D → ℝ` (`∀ d, 0 < c d`). -/
theorem dreze_equilibrium_rescale_invariant (E : SeqEconomy I J D G) (d₀ : D)
    (Λ : I → (D × G → ℝ) → (D × G → ℝ) → D → ℝ)
    (hcov : ∀ x : I → D × G → ℝ, IsScaleCovariant d₀ (fun i => Λ i (x i)))
    (c : D → ℝ) (hc : ∀ d, 0 < c d)
    (p : D × G → ℝ) (x : I → D × G → ℝ) (y : J → D × G → ℝ) :
    IsDrezeSeqEq E Λ (rescaleP c p) x y ↔ IsDrezeSeqEq E Λ p x y := by
  have hfirm : ∀ j y₁ y₂,
      drezeVal (fun i => E.θ i j) (fun i => Λ i (x i)) (rescaleP c p) y₁
        ≤ drezeVal (fun i => E.θ i j) (fun i => Λ i (x i)) (rescaleP c p) y₂
      ↔ drezeVal (fun i => E.θ i j) (fun i => Λ i (x i)) p y₁
        ≤ drezeVal (fun i => E.θ i j) (fun i => Λ i (x i)) p y₂ :=
    fun j y₁ y₂ => (dreze_val_rescale_invariant d₀ (fun i => E.θ i j) (fun i => Λ i (x i))
      (hcov x) c hc p).2 y₁ y₂
  have hbud : ∀ (i : I) (d : D) (x' : D × G → ℝ),
      vd (rescaleP c p) d x' ≤ vd (rescaleP c p) d (E.ω i) + ∑ j, E.θ i j * vd (rescaleP c p) d (y j)
      ↔ vd p d x' ≤ vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (y j) := by
    intro i d x'
    rw [vd_rescaleP, vd_rescaleP]
    have hsum : ∑ j, E.θ i j * vd (rescaleP c p) d (y j) = c d * ∑ j, E.θ i j * vd p d (y j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by rw [vd_rescaleP]; ring)
    rw [hsum, ← mul_add]
    exact mul_le_mul_iff_right₀ (hc d)
  unfold IsDrezeSeqEq
  constructor <;> rintro ⟨hy, hx, hclr⟩
  · refine ⟨fun j => ⟨(hy j).1, fun y' hy' => (hfirm j y' (y j)).1 ((hy j).2 y' hy')⟩,
      fun i => ⟨(hx i).1, fun d => (hbud i d (x i)).1 ((hx i).2.1 d),
        fun x' hx'0 hx'b => (hx i).2.2 x' hx'0 (fun d => (hbud i d x').2 (hx'b d))⟩, hclr⟩
  · refine ⟨fun j => ⟨(hy j).1, fun y' hy' => (hfirm j y' (y j)).2 ((hy j).2 y' hy')⟩,
      fun i => ⟨(hx i).1, fun d => (hbud i d (x i)).2 ((hx i).2.1 d),
        fun x' hx'0 hx'b => (hx i).2.2 x' hx'0 (fun d => (hbud i d x').1 (hx'b d))⟩, hclr⟩

/-- Effective Drèze price vector for enterprise `j`: `dg ↦ (∑ i, θ i j * Λ i (x i) p dg.1) * p dg`. -/
private def drezePrice (E : SeqEconomy I J D G)
    (Λ : I → (D × G → ℝ) → (D × G → ℝ) → D → ℝ)
    (j : J) (p : D × G → ℝ) (x : I → D × G → ℝ) : D × G → ℝ :=
  fun dg => (∑ i, E.θ i j * Λ i (x i) p dg.1) * p dg

omit [Nonempty D] [Nonempty G] [DecidableEq D] [DecidableEq G] in
private lemma val_drezePrice (E : SeqEconomy I J D G)
    (Λ : I → (D × G → ℝ) → (D × G → ℝ) → D → ℝ)
    (j : J) (p : D × G → ℝ) (x : I → D × G → ℝ) (y : D × G → ℝ) :
    val (drezePrice E Λ j p x) y = drezeVal (fun i => E.θ i j) (fun i => Λ i (x i)) p y := by
  unfold val drezePrice drezeVal vd
  rw [Fintype.sum_prod_type]
  have h1 : ∀ d : D, ∑ g : G, (∑ i, E.θ i j * Λ i (x i) p d) * p (d, g) * y (d, g)
      = ∑ i, E.θ i j * (Λ i (x i) p d * ∑ g, p (d, g) * y (d, g)) := fun d => by
    have ha : ∑ g, (∑ i, E.θ i j * Λ i (x i) p d) * p (d, g) * y (d, g)
        = (∑ i, E.θ i j * Λ i (x i) p d) * ∑ g, p (d, g) * y (d, g) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun g _ => by ring)
    rw [ha, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [Finset.sum_congr rfl (fun d _ => h1 d), Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)

private def drezeΓ (E : SeqEconomy I J D G)
    (Λ : I → (D × G → ℝ) → (D × G → ℝ) → D → ℝ)
    (z : (D × G → ℝ) × ((I → D × G → ℝ) × (J → D × G → ℝ))) :
    Set ((I → D × G → ℝ) × (J → D × G → ℝ)) :=
  {x' | ∀ i, x' i ∈ E.dem i (z.1, z.2.2)} ×ˢ
    {y' | ∀ j, y' j ∈ supply (E.Y j) (drezePrice E Λ j (retrP z.1) z.2.1)}

private theorem dreze_bounded (E : SeqEconomy I J D G)
    (Λ : I → (D × G → ℝ) → (D × G → ℝ) → D → ℝ)
    (hΛ_cont : ∀ i d, Continuous (fun pr : (D × G → ℝ) × (D × G → ℝ) => Λ i pr.1 pr.2 d)) :
    ∃ p ∈ Pset D G, ∃ x : I → D × G → ℝ, ∃ y : J → D × G → ℝ,
      (∀ j, y j ∈ E.Y j ∧
        ∀ y' ∈ E.Y j, drezeVal (fun i => E.θ i j) (fun i => Λ i (x i)) p y'
          ≤ drezeVal (fun i => E.θ i j) (fun i => Λ i (x i)) p (y j)) ∧
      (∀ i, (∀ s, 0 ≤ x i s ∧ x i s ≤ E.M) ∧
        (∀ d, vd p d (x i) ≤ vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (y j)) ∧
        ∀ x' : D × G → ℝ, (∀ s, 0 ≤ x' s ∧ x' s ≤ E.M) →
          (∀ d, vd p d x' ≤ vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (y j)) →
          E.U i x' ≤ E.U i (x i)) ∧
      ∀ s, ∑ i, x i s ≤ ∑ i, E.ω i s + ∑ j, y j s := by
  have hK : E.boxP.Nonempty :=
    ⟨(fun _ _ => 0, fun _ => 0), fun _ _ _ _ => ⟨le_rfl, E.M_nonneg⟩, fun j _ => E.Y_zero j⟩
  have hΓ_sub : ∀ z, drezeΓ E Λ z ⊆ E.boxP :=
    fun _ _ hu => ⟨fun i _ s _ => (hu.1 i).1.1 s, fun j _ => (hu.2 j).1⟩
  have hΓ_cvx : ∀ z, Convex ℝ (drezeΓ E Λ z) := fun z =>
    Convex.prod (fun _ hx _ hy _ _ ha hb hab i => E.dem_convex i _ (hx i) (hy i) ha hb hab)
      (fun _ hx _ hy _ _ ha hb hab j =>
        supply_convex (E.Y j) (E.Y_convex j) _ (hx j) (hy j) ha hb hab)
  have hΓ_ne : ∀ z, (drezeΓ E Λ z).Nonempty := fun z =>
    Set.Nonempty.prod
      ⟨fun i => (E.dem_nonempty i (z.1, z.2.2)).some,
        fun i => (E.dem_nonempty i (z.1, z.2.2)).some_mem⟩
      ⟨fun j => (supply_nonempty (E.Y j) (E.Y_compact j) ⟨0, E.Y_zero j⟩ _).some,
        fun j => (supply_nonempty (E.Y j) (E.Y_compact j) ⟨0, E.Y_zero j⟩ _).some_mem⟩
  have hΓ_cl : IsClosed {w : ((D × G → ℝ) × ((I → D × G → ℝ) × (J → D × G → ℝ))) ×
      ((I → D × G → ℝ) × (J → D × G → ℝ)) | w.2 ∈ drezeΓ E Λ w.1} := by
    have h1 : IsClosed {w : ((D × G → ℝ) × ((I → D × G → ℝ) × (J → D × G → ℝ))) ×
        ((I → D × G → ℝ) × (J → D × G → ℝ)) | ∀ i, w.2.1 i ∈ E.dem i (w.1.1, w.1.2.2)} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter (fun i => ?_)
      have hf : Continuous (fun w : ((D × G → ℝ) × ((I → D × G → ℝ) × (J → D × G → ℝ))) ×
          ((I → D × G → ℝ) × (J → D × G → ℝ)) => ((w.1.1, w.1.2.2), w.2.1 i)) :=
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk
          ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
      exact (E.dem_closed i).preimage hf
    have h2 : IsClosed {w : ((D × G → ℝ) × ((I → D × G → ℝ) × (J → D × G → ℝ))) ×
        ((I → D × G → ℝ) × (J → D × G → ℝ)) |
          ∀ j, w.2.2 j ∈ supply (E.Y j) (drezePrice E Λ j (retrP w.1.1) w.1.2.1)} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter (fun j => ?_)
      have hdp : Continuous (fun w : ((D × G → ℝ) × ((I → D × G → ℝ) × (J → D × G → ℝ))) ×
          ((I → D × G → ℝ) × (J → D × G → ℝ)) => drezePrice E Λ j (retrP w.1.1) w.1.2.1) := by
        refine continuous_pi (fun dg => ?_)
        have hsum : Continuous (fun w : ((D × G → ℝ) × ((I → D × G → ℝ) × (J → D × G → ℝ))) ×
            ((I → D × G → ℝ) × (J → D × G → ℝ)) =>
            ∑ i, E.θ i j * Λ i (w.1.2.1 i) (retrP w.1.1) dg.1) :=
          continuous_finsetSum Finset.univ (fun i _ => by
            have hpair : Continuous (fun w : ((D × G → ℝ) × ((I → D × G → ℝ) × (J → D × G → ℝ))) ×
                ((I → D × G → ℝ) × (J → D × G → ℝ)) => (w.1.2.1 i, retrP w.1.1)) :=
              ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
                (retrP_continuous.comp (continuous_fst.comp continuous_fst))
            have hΛi : Continuous (fun w : ((D × G → ℝ) × ((I → D × G → ℝ) × (J → D × G → ℝ))) ×
                ((I → D × G → ℝ) × (J → D × G → ℝ)) => Λ i (w.1.2.1 i) (retrP w.1.1) dg.1) :=
              (hΛ_cont i dg.1).comp hpair
            exact continuous_const.mul hΛi)
        have hp : Continuous (fun w : ((D × G → ℝ) × ((I → D × G → ℝ) × (J → D × G → ℝ))) ×
            ((I → D × G → ℝ) × (J → D × G → ℝ)) => retrP w.1.1 dg) :=
          (continuous_apply dg).comp (retrP_continuous.comp (continuous_fst.comp continuous_fst))
        exact hsum.mul hp
      have hf : Continuous (fun w : ((D × G → ℝ) × ((I → D × G → ℝ) × (J → D × G → ℝ))) ×
          ((I → D × G → ℝ) × (J → D × G → ℝ)) =>
          (drezePrice E Λ j (retrP w.1.1) w.1.2.1, w.2.2 j)) :=
        hdp.prodMk ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
      exact (supply_closedGraph (E.Y j) (E.Y_compact j).isClosed).preimage hf
    exact h1.inter h2
  obtain ⟨p, hp, a, ha, hmax⟩ := joint_gnd (Pset D G) Pset_convex Pset_compact Pset_nonempty
    E.boxP E.boxP_convex E.boxP_compact hK E.net E.net_continuous (drezeΓ E Λ)
    hΓ_sub hΓ_cvx hΓ_ne hΓ_cl
  have hr := retrP_fix p hp
  obtain ⟨hx, hy⟩ := ha
  have hyY : ∀ j, a.2 j ∈ E.Y j := fun j => (hy j).1
  have hcl : ∀ j, SeqEconomy.cl (E.c j) (a.2 j) = a.2 j :=
    fun j => SeqEconomy.cl_eq _ _ (E.Y_call j _ (hyY j))
  have hWp : ∀ i d, E.W i (p, a.2) d = vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (a.2 j) := by
    intro i d
    show vd (retrP p) d (E.ω i) + ∑ j, E.θ i j * vd (retrP p) d (SeqEconomy.cl (E.c j) (a.2 j)) = _
    rw [hr]
    exact congrArg _ (Finset.sum_congr rfl (fun j _ => by rw [hcl j]))
  have hbud : ∀ i d, vd p d (a.1 i) ≤ vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (a.2 j) := by
    intro i d
    have h := (hx i).1.2 d
    rw [hWp] at h
    have e : retrP (p, a.2).1 = p := hr
    rwa [e] at h
  have hwal : ∀ d, vd p d (E.net a) ≤ 0 := by
    intro d
    have e : vd p d (E.net a)
        = ∑ i, vd p d (a.1 i) - ∑ i, vd p d (E.ω i) - ∑ j, vd p d (a.2 j) := by
      show vd p d (∑ i, a.1 i - ∑ i, E.ω i - ∑ j, a.2 j) = _
      rw [vd_sub, vd_sub, vd_sum, vd_sum, vd_sum]
    have hsum : ∑ i, vd p d (a.1 i)
        ≤ ∑ i, (vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (a.2 j)) :=
      Finset.sum_le_sum (fun i _ => hbud i d)
    rw [Finset.sum_add_distrib, E.share_sum (fun j => vd p d (a.2 j))] at hsum
    rw [e]; linarith
  refine ⟨p, hp, a.1, a.2, fun j => ⟨hyY j, fun y' hy' => ?_⟩,
    fun i => ⟨(hx i).1.1, hbud i, fun x' hx'1 hx'2 => ?_⟩, fun s => ?_⟩
  · have h : val (drezePrice E Λ j (retrP p) a.1) y'
        ≤ val (drezePrice E Λ j (retrP p) a.1) (a.2 j) := (hy j).2 y' hy'
    rw [hr, val_drezePrice, val_drezePrice] at h
    exact h
  · refine (hx i).2 x' ⟨hx'1, fun d => ?_⟩
    rw [hWp]
    have e : retrP (p, a.2).1 = p := hr
    rw [e]; exact hx'2 d
  · obtain ⟨d, t⟩ := s
    have h := hmax (bump p d t) (bump_mem p hp d t)
    rw [bump_sum] at h
    have h2 := hwal d
    have h3 : E.net a (d, t) ≤ 0 := by linarith
    rw [E.net_apply] at h3; linarith

/-- **General scale-invariant Drèze (1974) sequential equilibrium existence:**
For any `SeqEconomy E` with semistrictly quasi-concave utilities and any continuous scale-covariant
shareholder MRS field `Λ i (x i) p d`, there exists `(p, x, y)` (`p ∈ Pset D G`) such that:
1. `IsDrezeSeqEq E Λ p x y` holds (unbounded date-by-date household optimality, endogenous
   shareholder-weighted Drèze enterprise optimality at equilibrium `x`, and exact/weak clearing);
2. EVERY owner stays strictly solvent at every date;
3. for EVERY strictly positive per-date rescaling `c : D → ℝ` (`∀ d, 0 < c d`),
   `IsDrezeSeqEq E Λ (rescaleP c p) x y` holds identically (zero dependence on cross-date
   normalisation conventions!). -/
theorem dreze_sequential_equilibrium_exists (E : SeqEconomy I J D G) (d₀ : D)
    (hss : ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x'))
    (Λ : I → (D × G → ℝ) → (D × G → ℝ) → D → ℝ)
    (hΛ_cont : ∀ i d, Continuous (fun pr : (D × G → ℝ) × (D × G → ℝ) => Λ i pr.1 pr.2 d))
    (hcov : ∀ x : I → D × G → ℝ, IsScaleCovariant d₀ (fun i => Λ i (x i))) :
    ∃ p ∈ Pset D G, ∃ x : I → D × G → ℝ, ∃ y : J → D × G → ℝ,
      IsDrezeSeqEq E Λ p x y ∧
      (∀ i d, 0 < vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (y j)) ∧
      (∀ c : D → ℝ, (∀ d, 0 < c d) → IsDrezeSeqEq E Λ (rescaleP c p) x y) := by
  obtain ⟨M', hM'0, hM'⟩ := E.toEconomy.exists_bound
  let E' : SeqEconomy I J D G := { E with M := M', M_nonneg := hM'0 }
  obtain ⟨p, hp, x, y, hy, hx, hf⟩ := dreze_bounded E' Λ hΛ_cont
  have hEq : IsDrezeSeqEq E Λ p x y := by
    refine ⟨hy, fun i => ⟨fun s => ((hx i).1 s).1, (hx i).2.1, ?_⟩, hf⟩
    intro x' hx'0 hx'b
    by_contra hcon
    have hlt : E.U i (x i) < E.U i x' := lt_of_not_ge hcon
    have hxM : ∀ s, x i s + 1 ≤ E'.M := by
      intro s
      have h1 : x i s ≤ ∑ k, x k s :=
        Finset.single_le_sum (f := fun k => x k s) (fun k _ => ((hx k).1 s).1) (Finset.mem_univ i)
      have h2 := hf s
      have h3 := hM' y (fun j => (hy j).1) s
      linarith
    obtain ⟨t, ht0, ht1, htM⟩ := small_step E'.M (x i) x' hxM
    have hz := (hx i).2.2 ((1 - t) • x i + t • x')
      (fun s => ⟨by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg (by linarith) ((hx i).1 s).1) (mul_nonneg ht0.le (hx'0 s)),
        by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact htM s⟩)
      (fun d => SeqEconomy.date_budget_lin p d (x i) x' _ t ((hx i).2.1 d) (hx'b d) ht0.le ht1.le)
    exact absurd hz (not_le.2 (hss i (x i) x' hlt t ht0 ht1))
  exact ⟨p, hp, x, y, hEq,
    fun i d => E.owner_solvent_each_date p hp y (fun j => (hy j).1) i d,
    fun c hc => (dreze_equilibrium_rescale_invariant E d₀ Λ hcov c hc p x y).2 hEq⟩

end DrezeSequentialGE

/-! ### Part 4: Concrete heterogeneous-MRS scale-invariant Drèze equilibrium witness -/

section ConcreteHeteroDreze

/-- Production set `Y = {(-t, (3/2) t) | t ∈ [0, 1]}`. -/
def drezeY : Set (Bool × Unit → ℝ) :=
  {y | ∃ t ∈ Set.Icc (0 : ℝ) 1, y (false, ()) = -t ∧ y (true, ()) = (3 / 2) * t}

/-- Exact nominal marginal rate of substitution of `logU` (`uLog1` derivative `1 / (x + 1)`):
`Λ_MRS i x p false = 1`,
`Λ_MRS i x p true  = ((∂logU_i/∂x₁) / p₁) / ((∂logU_i/∂x₀) / p₀)`. -/
def mrsLog (i : Bool) (x p : Bool × Unit → ℝ) (d : Bool) : ℝ :=
  if d then
    (if i then (1 / (x (true, ()) + 1)) / (3 / (x (false, ()) + 1))
     else (3 / (x (true, ()) + 1)) / (1 / (x (false, ()) + 1)))
    * (p (false, ()) / p (true, ()))
  else 1

/-- **Concrete heterogeneous-MRS Drèze witness:**
In a 2-household (`logU`), 2-date, 1-enterprise (`drezeY`, 50–50 ownership `θ = 1/2`, endowments
`ω = (2, 2)`) economy without equity trade:
- At equilibrium `y* = (-1, 3/2)` and `x* = (3/2, 11/4)`, household `false`'s physical MRS is `2`
  (preferring full operation `t = 1`) while household `true`'s physical MRS is `2/9` (preferring
  complete shutdown `t = 0`), so **shareholders strictly disagree** (`2 ≠ 2/9`);
- Yet the 50–50 Drèze shareholder-weighted objective selects `y* = (-1, 3/2)` uniquely and is
  **strictly invariant to EVERY strictly positive per-date price vector `(p₀, p₁)` and every
  per-date rescaling `c : Bool → ℝ` (`c d > 0`)**. -/
theorem dreze_heterogeneous_mrs_witness :
    let xStar : Bool → Bool × Unit → ℝ := fun _ s => if s.1 then 11 / 4 else 3 / 2
    let yStar : Bool × Unit → ℝ := fun s => if s.1 then 3 / 2 else -1
    let pOne : Bool × Unit → ℝ := fun _ => 1
    let θ : Bool → ℝ := fun _ => 1 / 2
    yStar ∈ drezeY ∧
    -- Exact physical clearing
    (∀ d : Bool, ∑ i : Bool, xStar i (d, ()) = (∑ _i : Bool, (2 : ℝ)) + yStar (d, ())) ∧
    -- Strict shareholder MRS disagreement at (1, 1): 2 vs 2/9
    (mrsLog false (xStar false) pOne true = 2 ∧
      mrsLog true (xStar true) pOne true = 2 / 9) ∧
    -- Household false prefers operation while household true prefers shutdown
    ((∑ d : Bool, mrsLog false (xStar false) pOne d * vd pOne d (0 : Bool × Unit → ℝ)
        < ∑ d : Bool, mrsLog false (xStar false) pOne d * vd pOne d yStar) ∧
      (∑ d : Bool, mrsLog true (xStar true) pOne d * vd pOne d yStar
        < ∑ d : Bool, mrsLog true (xStar true) pOne d * vd pOne d (0 : Bool × Unit → ℝ))) ∧
    -- For EVERY strictly positive price vector p, yStar uniquely maximises the 50–50 Drèze objective
    (∀ p : Bool × Unit → ℝ, (∀ dg, 0 < p dg) →
      (∀ y ∈ drezeY, y ≠ yStar →
        drezeVal θ (fun i => mrsLog i (xStar i)) p y
          < drezeVal θ (fun i => mrsLog i (xStar i)) p yStar) ∧
      (∀ c : Bool → ℝ, (∀ d, 0 < c d) → ∀ y,
        drezeVal θ (fun i => mrsLog i (xStar i)) (rescaleP c p) y
          = c false * drezeVal θ (fun i => mrsLog i (xStar i)) p y)) := by
  intro xStar yStar pOne θ
  have hy_mem : yStar ∈ drezeY := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [yStar], by simp [yStar]⟩
  have hclr : ∀ d : Bool, ∑ i : Bool, xStar i (d, ()) = (∑ _i : Bool, (2 : ℝ)) + yStar (d, ()) := by
    intro d; cases d
    · simp only [Fintype.sum_bool, xStar, yStar]; norm_num
    · simp only [Fintype.sum_bool, xStar, yStar]; norm_num
  have hmrs_f : ∀ p : Bool × Unit → ℝ,
      mrsLog false (xStar false) p true = 2 * (p (false, ()) / p (true, ())) := fun p => by
    unfold mrsLog; simp only [ite_true, Bool.false_eq_true, ite_false, xStar]; norm_num
  have hmrs_t : ∀ p : Bool × Unit → ℝ,
      mrsLog true (xStar true) p true = (2 / 9) * (p (false, ()) / p (true, ())) := fun p => by
    unfold mrsLog; simp only [ite_true, Bool.false_eq_true, ite_false, xStar]; norm_num
  have hmrs0 : ∀ i p, mrsLog i (xStar i) p false = 1 := fun i p => by
    unfold mrsLog; simp only [Bool.false_eq_true, ite_false]
  have hdreze_eval : ∀ (p : Bool × Unit → ℝ), (∀ dg, 0 < p dg) →
      ∀ (y : Bool × Unit → ℝ),
        drezeVal θ (fun i => mrsLog i (xStar i)) p y
          = p (false, ()) * (y (false, ()) + (10 / 9) * y (true, ())) := by
    intro p hp y
    unfold drezeVal vd
    simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
      hmrs_f, hmrs_t, hmrs0, θ]
    have hp1 : p (true, ()) ≠ 0 := (hp (true, ())).ne'
    field_simp [hp1]
    ring
  refine ⟨hy_mem, hclr,
    ⟨by rw [hmrs_f]; dsimp only [pOne]; norm_num, by rw [hmrs_t]; dsimp only [pOne]; norm_num⟩,
    ⟨?_, ?_⟩, ?_⟩
  · simp only [Fintype.sum_bool, hmrs_f, hmrs0, vd, Finset.univ_unique, Finset.sum_singleton,
      PUnit.default_eq_unit, pOne, yStar, Pi.zero_apply]
    norm_num
  · simp only [Fintype.sum_bool, hmrs_t, hmrs0, vd, Finset.univ_unique, Finset.sum_singleton,
      PUnit.default_eq_unit, pOne, yStar, Pi.zero_apply]
    norm_num
  · intro p hp
    refine ⟨fun y hy hne => ?_, fun c hc y => ?_⟩
    · obtain ⟨t, ht, h0, h1⟩ := hy
      rw [hdreze_eval p hp y, hdreze_eval p hp yStar, h0, h1]
      have hy0 : yStar (false, ()) = -1 := rfl
      have hy1 : yStar (true, ()) = 3 / 2 := rfl
      rw [hy0, hy1]
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · have hp0 := hp (false, ())
        nlinarith
      · exfalso; apply hne; funext ⟨d, ⟨⟩⟩
        cases d <;> simp [yStar, h0, h1]
    · have hp' : ∀ dg, 0 < rescaleP c p dg := fun ⟨d, g⟩ => mul_pos (hc d) (hp (d, g))
      rw [hdreze_eval (rescaleP c p) hp' y, hdreze_eval p hp y]
      unfold rescaleP; ring

end ConcreteHeteroDreze

end DrezeScaleInvariance

#print axioms DrezeScaleInvariance.stage846_not_rescale_invariant
#print axioms DrezeScaleInvariance.dreze_val_rescale_invariant
#print axioms DrezeScaleInvariance.dreze_fund_rescale_invariant
#print axioms DrezeScaleInvariance.dreze_fisher_unanimity
#print axioms DrezeScaleInvariance.dreze_equilibrium_rescale_invariant
#print axioms DrezeScaleInvariance.dreze_sequential_equilibrium_exists
#print axioms DrezeScaleInvariance.dreze_heterogeneous_mrs_witness
