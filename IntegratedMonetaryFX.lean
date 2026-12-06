import IntegratedOwnershipEconomy
import NetFX
import MoneyFX
import GrossSubstitutes

/-!
# Stage 848: Foreign investor receipt, nominal exchange rates, and price uniqueness in the integrated economy

Builds directly on Stage 846 (`IntegratedOwnershipEconomy`) and composes Stages 813 (`NetFX`),
842 (`GrossSubstitutes`), and 844 (`MoneyFX`) inside the integrated ownership-based equilibrium:

1. **Foreign investor required receipt `Q` and `NetFX` at endogenous equilibrium revenues
   (`integrated_foreign_receipt`, `integrated_foreign_receipt_in_fx`).**
   For any enterprise `j` in an `IntegratedOwnershipEconomy` equilibrium, operating-date revenues
   `X d = vd p d (y j)` are proved non-negative at every `d ≠ d₀` (and likewise in foreign-good
   units `X_fx d = vd p d (y j) / p (d, gF)` under strictly monotone preferences where every
   equilibrium goods price is strictly positive). Given weights `π` on `E.laterDates` with
   expected surplus `M = ∑_{d ∈ laterDates} π d * X d > 0` and a foreign investor requiring
   expected receipt `Q > 0`:
   * the least ownership share is `β* = Q / M`, feasible iff `Q ≤ M`, leaving expected domestic
     retained surplus `M - Q`;
   * with stranded opportunity cost `FXO = 0`, ownership never drains foreign exchange in any
     operating state (`0 ≤ NetFX.nfxOwn β* (X d) 0`), whereas an equal-expected-outflow fixed
     debt service `F = Q` drains foreign exchange strictly iff `X d < Q`;
   * ownership beats debt in low-revenue states (`β* * X d < Q`), trails in high-revenue states
     (`Q ≤ β* * X d`), and yields the exact same expected net FX contribution over `E.laterDates`.

2. **Cash-in-advance nominal price levels, nominal exchange rates, monetary neutrality, and
   worthlessness of finite-horizon fiat money inside the integrated economy
   (`integrated_aggregate_spending_pos`, `integrated_cash_in_advance_fx`, `integrated_fiat_worthless`).**
   Under strictly monotone preferences, every equilibrium goods price `p (d, g)` is strictly
   positive and aggregate real spending `V d = ∑ i, vd p d (x i)` is strictly positive at every
   date. Cash-in-advance pins down unique nominal price levels `P c d = M c d / V c d`, the law
   of one price on any traded good `gT` pins down the unique nominal exchange rate
   `e = (M_H / M_F) * (V_F / V_H)`, money scaling is neutral on all real integrated-equilibrium
   quantities, and unbacked finite-horizon fiat money has price zero at every date.

3. **Uniqueness on `PFin` and Lyapunov price stability (`eq_of_PFin_smul`,
   `integrated_gross_substitutes`).**
   For any continuous, homogeneous excess demand on the joint price space `(D × G) ⊕ J`:
   * under strict gross substitutes, any two strictly positive equilibria in `PFin D G J E.d₀`
     are not merely proportional — they are identically equal (`pv₁ = pv₂`);
   * under Walras' law and quantitative revealed preference along a discrete adjustment path,
     squared distance to `pv*` is non-increasing, excess demand vanishes, and every limit point
     is an equilibrium.

Not claimed: that strict gross substitutes holds for arbitrary `OwnershipEconomy` preferences
(false in general by Stages 233/353); why trades require local currency (cash-in-advance is a
stated constraint); or positive valuation of fiat money in an infinite horizon.
-/

noncomputable section
open scoped BigOperators
open Filter Topology GEOverlap MaximumTheorem ArrowDebreu SequentialEconomy
  IntegratedOwnershipEconomy

namespace IntegratedMonetaryFX

/-! ### Part 1: Foreign investor required receipt `Q` and `NetFX` inside the integrated equilibrium -/

section ForeignReceipt

variable {D : Type*}

/-- Core `NetFX` and least foreign share package over any finite operating-date set `s` with
non-negative revenues `X d ≥ 0`. -/
theorem foreign_receipt_on_finset (s : Finset D) (π X : D → ℝ)
    (hπ1 : ∑ d ∈ s, π d = 1) (hX : ∀ d ∈ s, 0 ≤ X d)
    (hM : 0 < ∑ d ∈ s, π d * X d) (Q : ℝ) :
    let M := ∑ d ∈ s, π d * X d
    let βstar := Q / M
    -- Least foreign share and domestic retention
    βstar * M = Q ∧ (βstar ≤ 1 ↔ Q ≤ M) ∧
    (∀ β : ℝ, Q ≤ β * M → βstar ≤ β) ∧
    (1 - βstar) * M = M - Q ∧
    -- State-by-state and expected NetFX comparison against equal-expected debt service F = Q
    (Q ≤ M → ∀ d ∈ s, 0 ≤ NetFX.nfxOwn βstar (X d) 0) ∧
    (∀ d ∈ s, NetFX.nfxDebt Q (X d) 0 < 0 ↔ X d < Q) ∧
    (∀ d ∈ s, ∀ O : ℝ, NetFX.nfxOwn βstar (X d) O - NetFX.nfxDebt Q (X d) O = Q - βstar * X d) ∧
    (∀ O : D → ℝ,
      ∑ d ∈ s, π d * NetFX.nfxOwn βstar (X d) (O d) =
      ∑ d ∈ s, π d * NetFX.nfxDebt Q (X d) (O d)) := by
  intro M βstar
  have hmin := NetFX.min_share (Q := Q) hM
  have hQle : ∀ β : ℝ, Q ≤ β * M → βstar ≤ β := fun β h => NetFX.min_share_least hM h
  have hret : (1 - βstar) * M = M - Q := NetFX.retention hM
  refine ⟨hmin.1, hmin.2, hQle, hret, ?_, ?_, ?_, ?_⟩
  · intro hQM d hd
    exact NetFX.stranded_own (hmin.2.2 hQM) (hX d hd)
  · intro d _
    exact NetFX.stranded_debt_neg_iff Q (X d)
  · intro d hd O
    rw [NetFX.own_minus_debt, max_eq_left (hX d hd)]
  · intro O
    have h1 : ∀ d ∈ s, π d * NetFX.nfxOwn βstar (X d) (O d)
        = π d * X d - βstar * (π d * X d) - π d * O d := fun d hd => by
      unfold NetFX.nfxOwn
      rw [max_eq_left (hX d hd)]
      ring
    have h2 : ∀ d ∈ s, π d * NetFX.nfxDebt Q (X d) (O d)
        = π d * X d - π d * Q - π d * O d := fun d _ => by
      unfold NetFX.nfxDebt
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hπ1, one_mul]
    have hbm : βstar * ∑ d ∈ s, π d * X d = Q := hmin.1
    linarith

/-- **Foreign investor required receipt `Q` inside the integrated equilibrium:**
in an equilibrium of `OwnershipEconomy`, any enterprise `j` has non-negative operating revenues
`X d = vd p d (y j)` at every `d ∈ E.laterDates`. Whenever expected operating surplus `M > 0`,
a foreign investor requiring expected receipt `Q > 0` enters at the least ownership share
`β* = Q / M` (feasible iff `Q ≤ M`), retaining `M - Q` domestically, with zero FX drain in every
operating state under ownership (when `FXO = 0`) vs. strict FX drain under debt iff `X d < Q`. -/
theorem integrated_foreign_receipt
    {I J F G : Type*} [Fintype I] [Fintype J] [Fintype F] [Fintype D] [Fintype G]
    [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq D] [DecidableEq G] [DecidableEq J]
    (E : OwnershipEconomy I J F D G)
    (hss : ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x'))
    (j : J) (π : D → ℝ) (hπ1 : ∑ d ∈ E.laterDates, π d = 1) :
    ∃ pv ∈ PFin D G J E.d₀, ∃ _x : I → D × G → ℝ, ∃ h : I → F → ℝ,
      ∃ y : J → D × G → ℝ, ∃ u : F → FundPlan J D G,
      let p := pg pv
      let X : D → ℝ := fun d => vd p d (y j)
      let M := ∑ d ∈ E.laterDates, π d * X d
      -- Equilibrium operating non-negativity, enterprise optimality, evidence IC, and clearing
      (∀ d ∈ E.laterDates, 0 ≤ X d) ∧
      (∀ j', y j' ∈ E.Y j' ∧ ∀ y' ∈ E.Y j', val p y' ≤ val p (y j')) ∧
      (∀ f d, d ≠ E.d₀ →
        ClaimsIncentive.gain (1 - E.αe f (u f).2.2)
          (val (blockD pv d) (E.Lfal f d)) (val (blockD pv d) (E.Kstk f d)) ≤ 0) ∧
      (∀ j', ∑ f, (∑ i, h i f) * (u f).1 j' ≤ 1) ∧
      -- Foreign investor required receipt Q and NetFX at the derived equilibrium revenues X
      (0 < M → ∀ Q : ℝ,
        let βstar := Q / M
        βstar * M = Q ∧ (βstar ≤ 1 ↔ Q ≤ M) ∧
        (∀ β : ℝ, Q ≤ β * M → βstar ≤ β) ∧
        (1 - βstar) * M = M - Q ∧
        (Q ≤ M → ∀ d ∈ E.laterDates, 0 ≤ NetFX.nfxOwn βstar (X d) 0) ∧
        (∀ d ∈ E.laterDates, NetFX.nfxDebt Q (X d) 0 < 0 ↔ X d < Q) ∧
        (∀ O : D → ℝ,
          ∑ d ∈ E.laterDates, π d * NetFX.nfxOwn βstar (X d) (O d) =
          ∑ d ∈ E.laterDates, π d * NetFX.nfxDebt Q (X d) (O d))) := by
  obtain ⟨pv, hpv, x, h, y, u, h1, _, _, h4, _, _, hc0J, _⟩ :=
    E.integrated_ownership_equilibrium hss
  have hX : ∀ d ∈ E.laterDates, 0 ≤ vd (pg pv) d (y j) := fun d hd =>
    (h1 j).2.2.2.1 d (E.mem_laterDates.1 hd)
  refine ⟨pv, hpv, x, h, y, u, hX, fun j' => ⟨(h1 j').1, (h1 j').2.1⟩,
    fun f d hd => ((h4 f).1 d hd).1, hc0J, fun hM Q => ?_⟩
  have hfr := foreign_receipt_on_finset E.laterDates π (fun d => vd (pg pv) d (y j))
    hπ1 hX hM Q
  exact ⟨hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1,
    hfr.2.2.2.2.2.2.2⟩

/-- **Foreign investor receipt measured in foreign-good units (`p (d, gF) > 0`):**
under strictly monotone preferences, every equilibrium goods price is strictly positive, so
converting operating revenue `vd p d (y j)` into units of a foreign traded good `gF` via the
endogenous equilibrium price `p (d, gF) > 0` yields well-defined non-negative foreign-unit
revenues `X_fx d = vd p d (y j) / p (d, gF) ≥ 0` obeying the exact least-share and `NetFX` laws. -/
theorem integrated_foreign_receipt_in_fx
    {I J F G : Type*} [Fintype I] [Fintype J] [Fintype F] [Fintype D] [Fintype G]
    [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G]
    [DecidableEq D] [DecidableEq G] [DecidableEq J]
    (E : OwnershipEconomy I J F D G)
    (hss : ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x'))
    (hmono : ∀ i (x x' : D × G → ℝ), (∀ s, x s ≤ x' s) → (∃ s, x s < x' s) → E.U i x < E.U i x')
    (j : J) (gF : G) (π : D → ℝ)
    (hπ1 : ∑ d ∈ E.laterDates, π d = 1) :
    ∃ pv ∈ PFin D G J E.d₀, ∃ _x : I → D × G → ℝ, ∃ _h : I → F → ℝ,
      ∃ y : J → D × G → ℝ, ∃ _u : F → FundPlan J D G,
      let p := pg pv
      let Xfx : D → ℝ := fun d => vd p d (y j) / p (d, gF)
      let Mfx := ∑ d ∈ E.laterDates, π d * Xfx d
      (∀ s, 0 < p s) ∧
      (∀ d ∈ E.laterDates, 0 ≤ Xfx d) ∧
      (0 < Mfx → ∀ Q : ℝ,
        let βstar := Q / Mfx
        βstar * Mfx = Q ∧ (βstar ≤ 1 ↔ Q ≤ Mfx) ∧
        (1 - βstar) * Mfx = Mfx - Q ∧
        (Q ≤ Mfx → ∀ d ∈ E.laterDates, 0 ≤ NetFX.nfxOwn βstar (Xfx d) 0) ∧
        (∀ d ∈ E.laterDates, NetFX.nfxDebt Q (Xfx d) 0 < 0 ↔ Xfx d < Q)) := by
  obtain ⟨pv, hpv, x, h, y, u, h1, _, _, _, h5, hc0G, hc0J, hcD⟩ :=
    E.integrated_ownership_equilibrium hss
  have hsm := strict_monotone_clearing E hmono hpv (fun j' d hd => (h1 j').2.2.2.1 d hd)
    (fun i => ⟨(h5 i).1, (h5 i).2.1, (h5 i).2.2.1, (h5 i).2.2.2.1, (h5 i).2.2.2.2.1⟩)
    hc0G hc0J hcD
  have hp_pos : ∀ s, 0 < pg pv s := hsm.1
  have hXfx : ∀ d ∈ E.laterDates, 0 ≤ vd (pg pv) d (y j) / pg pv (d, gF) := fun d hd =>
    div_nonneg ((h1 j).2.2.2.1 d (E.mem_laterDates.1 hd)) (hp_pos (d, gF)).le
  refine ⟨pv, hpv, x, h, y, u, hp_pos, hXfx, fun hM Q => ?_⟩
  have hfr := foreign_receipt_on_finset E.laterDates π (fun d => vd (pg pv) d (y j) / pg pv (d, gF))
    hπ1 hXfx hM Q
  exact ⟨hfr.1, hfr.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1⟩

end ForeignReceipt

/-! ### Part 2: Cash-in-advance price levels, nominal exchange rates, and fiat money in the integrated economy -/

section MonetaryFX

variable {I J F D G : Type*} [Fintype I] [Fintype J] [Fintype F] [Fintype D] [Fintype G]
  [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G]
  [DecidableEq D] [DecidableEq G] [DecidableEq J]

omit [Nonempty J] [Nonempty F] [DecidableEq J] in
/-- Under strictly monotone preferences, aggregate date-`d` real household spending is strictly
positive at every later date `d ≠ d₀` in any integrated equilibrium (and endowment value is
strictly positive at every date `d`). -/
theorem integrated_aggregate_spending_pos (E : OwnershipEconomy I J F D G)
    (hmono : ∀ i (x x' : D × G → ℝ), (∀ s, x s ≤ x' s) → (∃ s, x s < x' s) → E.U i x < E.U i x')
    {pv : ((D × G) ⊕ J) → ℝ} (hpv : pv ∈ PFin D G J E.d₀)
    {x : I → D × G → ℝ} {h : I → F → ℝ} {y : J → D × G → ℝ} {u : F → FundPlan J D G}
    (hy_op : ∀ j d, d ≠ E.d₀ → 0 ≤ vd (pg pv) d (y j))
    (hdiv_nn : ∀ f d, d ≠ E.d₀ → 0 ≤ (∑ j, (u f).1 j * vd (pg pv) d (y j))
      + (val (blockD pv d) ((u f).2.1 d)
        - (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
        - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d)))
    (hβ_le : ∀ f, E.βe f (u f).2.2 ≤ 1)
    (hx : ∀ i, (∀ s, 0 ≤ x i s) ∧ (∀ f, 0 ≤ h i f) ∧
      (vd (pg pv) E.d₀ (x i) + ∑ f, ((∑ j, ve pv j * (u f).1 j)
          + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)) * h i f
        ≤ vd (pg pv) E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (ve pv j + vd (pg pv) E.d₀ (y j))) ∧
      (∀ d, d ≠ E.d₀ → vd (pg pv) d (x i)
        ≤ vd (pg pv) d (E.ω i) + ∑ f, ((∑ k, h k f) * E.γ i f d *
            ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d))
          + h i f * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
            + (val (blockD pv d) ((u f).2.1 d)
              - (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
              - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d))))) ∧
      (∀ (x' : D × G → ℝ) (h' : F → ℝ), (∀ s, 0 ≤ x' s) → (∀ f, 0 ≤ h' f) →
        (vd (pg pv) E.d₀ x' + ∑ f, ((∑ j, ve pv j * (u f).1 j)
            + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)) * h' f
          ≤ vd (pg pv) E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (ve pv j + vd (pg pv) E.d₀ (y j))) →
        (∀ d, d ≠ E.d₀ → vd (pg pv) d x'
          ≤ vd (pg pv) d (E.ω i) + ∑ f, ((∑ k, h k f) * E.γ i f d *
              ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d))
            + h' f * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
              + (val (blockD pv d) ((u f).2.1 d)
                - (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
                - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d))))) →
        E.U i x' ≤ E.U i (x i)))
    (hc0G : ∀ g, (∑ i, x i (E.d₀, g)) + (∑ f, ∑ d ∈ E.laterDates, (∑ i, h i f) * (u f).2.1 d g)
      ≤ (∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g))
    (hc0J : ∀ j, ∑ f, (∑ i, h i f) * (u f).1 j ≤ 1)
    (hcD : ∀ d, d ≠ E.d₀ → ∀ g, ∑ i, x i (d, g)
      ≤ (∑ i, E.ω i (d, g)) + (∑ j, y j (d, g)) + ∑ f, (∑ i, h i f) * (u f).2.1 d g) :
    (∀ s, 0 < pg pv s) ∧
    (∀ d, 0 < ∑ i, vd (pg pv) d (E.ω i)) ∧
    (∀ d, d ≠ E.d₀ → 0 < ∑ i, vd (pg pv) d (x i)) := by
  have hsm := strict_monotone_clearing E hmono hpv hy_op hx hc0G hc0J hcD
  have hp_pos : ∀ s, 0 < pg pv s := hsm.1
  have hω_pos : ∀ i d, 0 < vd (pg pv) d (E.ω i) := fun i d => by
    unfold vd
    exact Finset.sum_pos (fun g _ => mul_pos (hp_pos (d, g)) (E.ω_pos i (d, g))) Finset.univ_nonempty
  refine ⟨hp_pos, fun d => Finset.sum_pos (fun i _ => hω_pos i d) Finset.univ_nonempty, fun d hd => ?_⟩
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  have hb := (hsm.2.1 i).2 d hd
  have hnn_f : 0 ≤ ∑ f, ((∑ k, h k f) * E.γ i f d *
      ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d))
      + h i f * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
        + (val (blockD pv d) ((u f).2.1 d)
          - (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
          - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d)))) := by
    refine Finset.sum_nonneg (fun f _ => add_nonneg ?_ (mul_nonneg ((hx i).2.1 f) (hdiv_nn f d hd)))
    have hH0 : 0 ≤ ∑ k, h k f := Finset.sum_nonneg (fun k _ => (hx k).2.1 f)
    have hL0 : 0 ≤ val (blockD pv d) (E.Lhon f d) :=
      Finset.sum_nonneg (fun g _ => mul_nonneg ((hpv.2 d hd).1 g) (E.Lhon_nonneg f d g))
    exact mul_nonneg (mul_nonneg hH0 (E.γ_nonneg i f d))
      (mul_nonneg (by linarith [hβ_le f]) hL0)
  linarith [hω_pos i d]

/-- **Cash-in-advance nominal price levels, nominal exchange rates, and neutrality inside the
integrated economy:** under strictly monotone preferences, every equilibrium goods price
`p (d, gT)` is strictly positive and every currency area's real endowment/trade volume is
strictly positive, pinning down unique nominal price levels `P_H = M_H / V_H`, `P_F = M_F / V_F`,
unique nominal exchange rate `e = (M_H / M_F) * (V_F / V_H)` via the law of one price on `gT`,
and exact monetary neutrality on all real integrated-equilibrium quantities. -/
theorem integrated_cash_in_advance_fx (E : OwnershipEconomy I J F D G)
    (hss : ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x'))
    (hmono : ∀ i (x x' : D × G → ℝ), (∀ s, x s ≤ x' s) → (∃ s, x s < x' s) → E.U i x < E.U i x') :
    ∃ pv ∈ PFin D G J E.d₀, ∃ x : I → D × G → ℝ, ∃ _h : I → F → ℝ,
      ∃ _y : J → D × G → ℝ, ∃ _u : F → FundPlan J D G,
      (∀ s, 0 < pg pv s) ∧
      (∀ d, d ≠ E.d₀ → 0 < ∑ i, vd (pg pv) d (x i)) ∧
      (∀ (d : D) (gT : G) (MH MF VH VF PH PF e : ℝ),
        0 < MF → 0 < VH → 0 < VF →
        PH * VH = MH → PF * VF = MF → e * PF * pg pv (d, gT) = PH * pg pv (d, gT) →
        PH = MH / VH ∧ PF = MF / VF ∧ e = PH / PF ∧ e = (MH / MF) * (VF / VH) ∧
        ∀ lam : ℝ,
          (lam * MH) / VH = lam * (MH / VH) ∧
          ((lam * MH) / VH) / (MF / VF) = lam * ((MH / VH) / (MF / VF))) := by
  obtain ⟨pv, hpv, x, h, y, u, h1, h2, h3, _, h5, hc0G, hc0J, hcD⟩ :=
    E.integrated_ownership_equilibrium hss
  have hpos := integrated_aggregate_spending_pos E hmono hpv
    (fun j d hd => (h1 j).2.2.2.1 d hd)
    (fun f d hd => (h3 f d hd).2)
    (fun f => (E.βe_bounds f (u f).2.2 (h2 f).1.2.2.2.1).2)
    (fun i => ⟨(h5 i).1, (h5 i).2.1, (h5 i).2.2.1, (h5 i).2.2.2.1, (h5 i).2.2.2.2.1⟩)
    hc0G hc0J hcD
  refine ⟨pv, hpv, x, h, y, u, hpos.1, hpos.2.2,
    fun d gT MH MF VH VF PH PF e hMF hVH hVF hH hF hlop => ?_⟩
  have hPH := (MoneyFX.price_level hVH).1 hH
  have hPF := (MoneyFX.price_level hVF).1 hF
  have hfx := MoneyFX.nominal_fx hMF hVH hVF (hpos.1 (d, gT)) hH hF hlop
  exact ⟨hPH, hPF, hfx.1, hfx.2, fun lam => MoneyFX.neutral hVH hVF hMF⟩

omit [Fintype I] [Fintype J] [Fintype F] [Fintype D] [Fintype G]
  [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G]
  [DecidableEq D] [DecidableEq G] [DecidableEq J] in
/-- **Finite-horizon unbacked money is worthless:** composing Stage 844 (`MoneyFX.fiat_worthless`)
directly with positive goods prices and strictly monotone utility. -/
theorem integrated_fiat_worthless {S H : Type*} [Fintype S] [DecidableEq S] [Fintype H]
    (q : ℕ → ℝ) (hq : ∀ t, 0 ≤ q t) (T : ℕ) (hT : q (T + 1) = 0)
    (M : ℝ) (hM : 0 < M)
    (hmarket : ∀ t, q (t + 1) = 0 → 0 < q t →
      ∃ (p : S → ℝ) (g : S) (w m0 : H → ℝ) (U : H → (S → ℝ) → ℝ) (V : H → ℝ → ℝ)
        (z : H → (S → ℝ) × ℝ),
        0 < p g ∧ (∑ h, (z h).2 = M) ∧
        (∀ h, (∀ x : S → ℝ, ∀ c : ℝ, 0 < c → U h x < U h (x + c • Pi.single g 1)) ∧
          MoneyFX.feas p (q t) (w h) (m0 h) (z h) ∧
          ∀ z', MoneyFX.feas p (q t) (w h) (m0 h) z' →
            U h z'.1 + V h (q (t + 1) * z'.2) ≤ U h (z h).1 + V h (q (t + 1) * (z h).2))) :
    ∀ t, t ≤ T + 1 → q t = 0 := by
  refine MoneyFX.fiat_worthless q hq T hT (fun t hnext hpos => ?_)
  obtain ⟨p, g, w, m0, U, V, z, hpg, hclear, hhh⟩ := hmarket t hnext hpos
  have hzero : ∀ h, (z h).2 = 0 := fun h =>
    MoneyFX.no_hold hpos hnext hpg (hhh h).1 (hhh h).2.1 (hhh h).2.2
  exact MoneyFX.step_of_households hM hclear hzero

end MonetaryFX

/-! ### Part 3: Uniqueness on `PFin` and Lyapunov stability under gross substitutes -/

section UniquenessAndStability

variable {D G J : Type*} [Fintype D] [Fintype G] [Fintype J] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
/-- Two proportional vectors in `PFin D G J d₀` (with positive scale factor `t > 0`) are
identically equal, since the date-`d₀` simplex sums to `1`. -/
theorem eq_of_PFin_smul {d₀ : D} {pv₁ pv₂ : ((D × G) ⊕ J) → ℝ}
    (h1 : pv₁ ∈ PFin D G J d₀) (h2 : pv₂ ∈ PFin D G J d₀)
    {t : ℝ} (ht : pv₂ = t • pv₁) : pv₁ = pv₂ := by
  have hs1 : ∑ s : G ⊕ J, block0 d₀ pv₁ s = 1 := h1.1.2
  have hs2 : ∑ s : G ⊕ J, block0 d₀ pv₂ s = 1 := h2.1.2
  have hscale : ∑ s : G ⊕ J, block0 d₀ pv₂ s = t * ∑ s : G ⊕ J, block0 d₀ pv₁ s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    cases s with
    | inl g => simp only [block0, ht, Pi.smul_apply, smul_eq_mul]
    | inr j => simp only [block0, ht, Pi.smul_apply, smul_eq_mul]
  rw [hs1, hs2, mul_one] at hscale
  rw [ht, ← hscale, one_smul]

omit [DecidableEq D] in
/-- **Uniqueness on `PFin` and Lyapunov stability on the integrated joint price space `(D × G) ⊕ J`:**
if an aggregate excess demand `z` on the joint price space has strict gross substitutes and is
homogeneous of degree zero, then any two strictly positive equilibria in `PFin D G J d₀` are
identically equal; and along any discrete adjustment path satisfying Walras' law and quantitative
revealed preference, squared distance to `pv*` never increases, excess demand vanishes, and every
limit point is an equilibrium. -/
theorem integrated_gross_substitutes [Nonempty J] (d₀ : D)
    (z : (((D × G) ⊕ J) → ℝ) → ((D × G) ⊕ J) → ℝ) :
    -- (i) Exact uniqueness in PFin under strict gross substitutes and degree-0 homogeneity
    (GrossSubstitutes.GrossSub z → GrossSubstitutes.Homog z →
      ∀ pv₁ pv₂, pv₁ ∈ PFin D G J d₀ → pv₂ ∈ PFin D G J d₀ →
        (∀ s, 0 < pv₁ s) → (∀ s, 0 < pv₂ s) → z pv₁ = 0 → z pv₂ = 0 → pv₁ = pv₂) ∧
    -- (ii) Lyapunov stability, vanishing excess demand, and equilibrium limit points
    (Continuous z → ∀ (pvstar : ((D × G) ⊕ J) → ℝ) (h m : ℝ) (p : ℕ → ((D × G) ⊕ J) → ℝ),
      0 < h → 0 < m → h ≤ m → GrossSubstitutes.IsPath z h p →
      (∀ t, ∑ s, p t s * z (p t) s = 0) →
      (∀ t, m * GrossSubstitutes.N (z (p t)) ≤ ∑ s, pvstar s * z (p t) s) →
      (∀ t, GrossSubstitutes.d2 (p (t + 1)) pvstar ≤ GrossSubstitutes.d2 (p t) pvstar) ∧
      Tendsto (fun t => GrossSubstitutes.N (z (p t))) atTop (𝓝 0) ∧
      ∃ pbar, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (p ∘ φ) atTop (𝓝 pbar) ∧ z pbar = 0) := by
  have : Nonempty ((D × G) ⊕ J) := ⟨Sum.inr (Classical.arbitrary J)⟩
  refine ⟨fun hgs hhom pv₁ pv₂ h1 h2 hp1 hp2 hz1 hz2 => ?_,
    fun hcont pvstar h m p hh hm hhm hpath hw hr =>
      ⟨GrossSubstitutes.dist_le hh hm hhm hpath hw hr,
       GrossSubstitutes.convergence hh hm hhm hpath hw hr,
       GrossSubstitutes.limit_equilibrium hcont hh hm hhm hpath hw hr⟩⟩
  obtain ⟨t, _, hsmul⟩ := GrossSubstitutes.unique_of_grossSub hgs hhom hp1 hp2 hz1 hz2
  exact eq_of_PFin_smul h1 h2 hsmul

end UniquenessAndStability

end IntegratedMonetaryFX

#print axioms IntegratedMonetaryFX.foreign_receipt_on_finset
#print axioms IntegratedMonetaryFX.integrated_foreign_receipt
#print axioms IntegratedMonetaryFX.integrated_foreign_receipt_in_fx
#print axioms IntegratedMonetaryFX.integrated_aggregate_spending_pos
#print axioms IntegratedMonetaryFX.integrated_cash_in_advance_fx
#print axioms IntegratedMonetaryFX.integrated_fiat_worthless
#print axioms IntegratedMonetaryFX.eq_of_PFin_smul
#print axioms IntegratedMonetaryFX.integrated_gross_substitutes
