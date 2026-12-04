import ArrowDebreuGeneral

/-! Stage 839 (draft): a general dynamic economy, with every price derived.

Commodities are pairs `(d, g)`: a date-event `d` in any finite set `D` (dates, or nodes of an event tree, so
uncertainty with contingent goods is included) and a good `g` in any finite set `G` (consumption goods, energy,
the traded goods of several currency areas, capital services). Households have continuous quasi-concave utility over
whole paths and positive endowment paths. Enterprises and funds `j` have compact convex production sets over paths
(inputs at early dates, outputs at later ones) and are owned through shares `θ i j`; there are no debt contracts.
Primitives may differ across dates, so a change of technology, depreciation, endowments or trade conditions at a date
`t0` is part of the data.

`general_dynamic` proves, for every such economy (with semi-strictly quasi-concave, locally non-satiated utility):

(i)   **Equilibrium exists and is efficient**: a price path `p (d, g)` on the simplex, production plans that maximise
      each enterprise's value, consumption paths that maximise utility on each budget (endowment value plus
      ownership dividends), clearing in every good at every date, free goods only in surplus, and no feasible
      reallocation that makes one household better off and none worse off (stage 242 family, `ArrowDebreuGeneral`).
(ii)  **Owners' claims never default**: every dividend `θ i j · p·y j` is non-negative and dividends exhaust value:
      no income goes to fixed claims.
(iii) **Prices are positive where wanted**: a good that some household would like more of has a positive price
      (`price_pos`); so the relative price of the traded goods of two currency areas, the real exchange rate
      `p (d, F) / p (d, H)`, is derived and positive whenever both goods are wanted.
(iv)  **Energy values are derived**: an enterprise that turns energy `e` into output `o` at rate `a`, up to capacity
      `cap`, runs at capacity when `a · p o > p e` and shuts when `a · p o < p e` (`energy_use`). The per-unit value of
      energy in that use, supplied in stages 795–832, is `a · p o`, and the shadow price of energy is `p e`; both are
      now equilibrium prices.

`regime_change_ge` applies (i)–(ii) to two economies with the same ownership shares, the economy before and after an
unforeseen change: markets re-open at the change, households keep their shares, a new efficient equilibrium exists,
and every ownership claim is again paid without default.

Not claimed: uniqueness or stability of the equilibrium (stages 233 and 353: these assumptions restrict aggregate
excess demand only through continuity and Walras' law); convergence of any
adjustment process to the new equilibrium; an infinite horizon (finite `D` only here; stage 364 treats an infinite
horizon for a narrower economy); money and nominal exchange rates (rates here are relative prices of goods). Trading
is in dated goods with one budget per household, so forward sales of goods are allowed; a date-by-date budget with
ownership as the only store of value is not proved here. The relative price of a good at two dates is a price of
goods, not a contractual interest rate, but it need not equal one. -/
noncomputable section
open scoped BigOperators
open Finset

namespace DynamicEconomy
open GEOverlap MaximumTheorem ArrowDebreu

section Prices
variable {S : Type*} [Fintype S] [DecidableEq S]

theorem val_single (p : S → ℝ) (s : S) : val p (Pi.single s 1) = p s := by
  simp [MaximumTheorem.val, Pi.single_apply]

omit [DecidableEq S] in
theorem val_add (p x z : S → ℝ) : val p (x + z) = val p x + val p z := by
  simp only [MaximumTheorem.val, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [DecidableEq S] in
theorem val_sub (p x z : S → ℝ) : val p (x - z) = val p x - val p z := by
  simp only [MaximumTheorem.val, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq S] in
theorem val_smul (p d : S → ℝ) (t : ℝ) : val p (t • d) = t * val p d := by
  simp only [MaximumTheorem.val, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun s _ => by ring)

/-- A good that a household would like more of has a positive price at its optimum. -/
theorem price_pos {U : (S → ℝ) → ℝ} {p x : S → ℝ} {w : ℝ} (hp : ∀ s, 0 ≤ p s)
    (hx : x ∈ budgetU p w) (hopt : ∀ x' ∈ budgetU p w, U x' ≤ U x) {s : S}
    (hmore : U x < U (x + Pi.single s 1)) : 0 < p s := by
  rcases (hp s).lt_or_eq with h | h
  · exact h
  · refine absurd (hopt _ ⟨fun t => ?_, ?_⟩) (not_le.2 hmore)
    · show 0 ≤ x t + (Pi.single s (1 : ℝ) : S → ℝ) t
      rw [Pi.single_apply]
      split_ifs <;> linarith [hx.1 t]
    · rw [val_add, val_single, ← h, add_zero]
      exact hx.2

/-- A technology that runs a fixed process `d` at any level in `[0, cap]`. -/
def line (d : S → ℝ) (cap : ℝ) : Set (S → ℝ) := (fun t : ℝ => t • d) '' Set.Icc 0 cap

omit [Fintype S] [DecidableEq S] in
theorem line_compact (d : S → ℝ) (cap : ℝ) : IsCompact (line d cap) :=
  isCompact_Icc.image (continuous_id.smul continuous_const)

omit [Fintype S] [DecidableEq S] in
theorem line_convex (d : S → ℝ) (cap : ℝ) : Convex ℝ (line d cap) := by
  rintro _ ⟨t1, ht1, rfl⟩ _ ⟨t2, ht2, rfl⟩ a b ha hb hab
  refine ⟨a * t1 + b * t2, ⟨add_nonneg (mul_nonneg ha ht1.1) (mul_nonneg hb ht2.1), ?_⟩, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left ht1.2 ha
    have h2 := mul_le_mul_of_nonneg_left ht2.2 hb
    have : a * cap + b * cap = cap := by rw [← add_mul, hab, one_mul]
    linarith
  · show (a * t1 + b * t2) • d = a • (t1 • d) + b • (t2 • d)
    rw [add_smul, smul_smul, smul_smul]

omit [Fintype S] [DecidableEq S] in
theorem line_zero (d : S → ℝ) {cap : ℝ} (h : 0 ≤ cap) : (0 : S → ℝ) ∈ line d cap :=
  ⟨0, ⟨le_rfl, h⟩, zero_smul _ _⟩

omit [DecidableEq S] in
/-- A value-maximising line technology runs at capacity when the process has positive value. -/
theorem line_full {p d y : S → ℝ} {cap : ℝ} (hcap : 0 ≤ cap) (hy : y ∈ line d cap)
    (hopt : ∀ y' ∈ line d cap, val p y' ≤ val p y) (hv : 0 < val p d) : y = cap • d := by
  obtain ⟨t, ht, rfl⟩ := hy
  have h := hopt (cap • d) ⟨cap, ⟨hcap, le_rfl⟩, rfl⟩
  rw [val_smul, val_smul] at h
  have : cap ≤ t := le_of_mul_le_mul_right h hv
  show t • d = cap • d
  rw [le_antisymm ht.2 this]

omit [DecidableEq S] in
/-- ... and shuts when the process has negative value. -/
theorem line_off {p d y : S → ℝ} {cap : ℝ} (hcap : 0 ≤ cap) (hy : y ∈ line d cap)
    (hopt : ∀ y' ∈ line d cap, val p y' ≤ val p y) (hv : val p d < 0) : y = 0 := by
  obtain ⟨t, ht, rfl⟩ := hy
  have h := hopt 0 (line_zero d hcap)
  rw [val_smul] at h
  have h0 : val p (0 : S → ℝ) = 0 := by simp [MaximumTheorem.val]
  rw [h0] at h
  have ht0 : t = 0 := by
    by_contra hne
    have := mul_neg_of_pos_of_neg (lt_of_le_of_ne ht.1 (Ne.symm hne)) hv
    linarith
  show t • d = 0
  rw [ht0, zero_smul]

/-- The process of an energy use: `a` units of output `o` per unit of energy `e`. -/
def use (e o : S) (a : ℝ) : S → ℝ := a • Pi.single o 1 - Pi.single e 1

theorem val_use (p : S → ℝ) (e o : S) (a : ℝ) : val p (use e o a) = a * p o - p e := by
  rw [use, val_sub, val_smul, val_single, val_single]

/-- **Energy values are derived.** At the value-maximising plan an energy use runs at capacity when the value of
its output per unit of energy, `a · p o`, exceeds the price of energy, and shuts when it falls short. -/
theorem energy_use {p y : S → ℝ} {e o : S} {a cap : ℝ} (hcap : 0 ≤ cap) (hy : y ∈ line (use e o a) cap)
    (hopt : ∀ y' ∈ line (use e o a) cap, val p y' ≤ val p y) :
    (p e < a * p o → y = cap • use e o a) ∧ (a * p o < p e → y = 0) :=
  ⟨fun h => line_full hcap hy hopt (by rw [val_use]; linarith),
   fun h => line_off hcap hy hopt (by rw [val_use]; linarith)⟩

end Prices

section Dynamic
variable {I J D G : Type*} [Fintype I] [Fintype J] [Fintype D] [Fintype G] [Nonempty D] [Nonempty G]
  [DecidableEq D] [DecidableEq G]

omit [Nonempty D] [Nonempty G] [DecidableEq D] [DecidableEq G] in
/-- Profit of a value-maximising plan is non-negative, since inaction is available. -/
theorem dividend_nonneg (E : Economy I J (D × G)) {p : D × G → ℝ}
    {y : J → D × G → ℝ} (hy : ∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) (i : I) (j : J) :
    0 ≤ E.θ i j * val p (y j) := by
  have h := (hy j).2 0 (E.Y_zero j)
  have h0 : val p (0 : D × G → ℝ) = 0 := by simp [MaximumTheorem.val]
  rw [h0] at h
  exact mul_nonneg (E.θ_nonneg i j) h

/-- **A general dynamic economy.** -/
theorem general_dynamic (E : Economy I J (D × G))
    (hss : ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x'))
    (hns : ∀ (i : I) (x : D × G → ℝ), (∀ s, 0 ≤ x s) →
      ∃ x' : D × G → ℝ, (∀ s, 0 ≤ x' s) ∧ E.U i x < E.U i x') :
    ∃ p ∈ priceSimplex (D × G), ∃ x : I → D × G → ℝ, ∃ y : J → D × G → ℝ,
      -- (i) equilibrium
      (∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
      (∀ i, x i ∈ budgetU p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)) ∧
        ∀ x' ∈ budgetU p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)), E.U i x' ≤ E.U i (x i)) ∧
      (∀ d g, ∑ i, x i (d, g) ≤ ∑ i, E.ω i (d, g) + ∑ j, y j (d, g)) ∧
      (∀ d g, p (d, g) * (∑ i, E.ω i (d, g) + ∑ j, y j (d, g) - ∑ i, x i (d, g)) = 0) ∧
      (∀ (x' : I → D × G → ℝ) (y' : J → D × G → ℝ), (∀ j, y' j ∈ E.Y j) → (∀ i s, 0 ≤ x' i s) →
        (∀ s, ∑ i, x' i s ≤ ∑ i, E.ω i s + ∑ j, y' j s) →
        (∀ i, E.U i (x i) ≤ E.U i (x' i)) → ∀ i, ¬ E.U i (x i) < E.U i (x' i)) ∧
      -- (ii) owners' claims
      (∀ i j, 0 ≤ E.θ i j * val p (y j)) ∧
      (∑ i, ∑ j, E.θ i j * val p (y j) = ∑ j, val p (y j)) ∧
      -- (iii) positive prices and the real exchange rate
      (∀ d g, (∃ i, E.U i (x i) < E.U i (x i + Pi.single (d, g) 1)) → 0 < p (d, g)) ∧
      (∀ d H F, (∃ i, E.U i (x i) < E.U i (x i + Pi.single (d, H) 1)) →
        (∃ i, E.U i (x i) < E.U i (x i + Pi.single (d, F) 1)) → 0 < p (d, F) / p (d, H)) ∧
      -- (iv) energy values
      (∀ j e o a cap, E.Y j = line (use e o a) cap → 0 ≤ cap →
        (p e < a * p o → y j = cap • use e o a) ∧ (a * p o < p e → y j = 0)) := by
  obtain ⟨p, hp, x, y, hy, hx, hf, hfree⟩ := E.competitive_equilibrium hss hns
  have hpos : ∀ d g, (∃ i, E.U i (x i) < E.U i (x i + Pi.single (d, g) 1)) → 0 < p (d, g) :=
    fun d g ⟨i, hi⟩ => price_pos hp.1 (hx i).1 (hx i).2 hi
  refine ⟨p, hp, x, y, hy, hx, fun d g => hf (d, g), fun d g => hfree (d, g),
    fun x' y' hy' hx'0 hfeas hweak => E.first_welfare hss hns p hp x y hy hx x' y' hy' hx'0 hfeas hweak,
    dividend_nonneg E hy, E.dividends_exhaust_profit p y, hpos,
    fun d H F hH hF => div_pos (hpos d F hF) (hpos d H hH), ?_⟩
  intro j e o a cap hY hcap
  have hyj : y j ∈ line (use e o a) cap := hY ▸ (hy j).1
  have hoptj : ∀ y' ∈ line (use e o a) cap, val p y' ≤ val p (y j) := fun y' h' => (hy j).2 y' (hY ▸ h')
  exact energy_use hcap hyj hoptj

/-- **An unforeseen change of regime.** Before and after the change the economy has the same ownership shares
(the only claims households hold); markets re-open at the change with the new primitives. Both regimes have an
efficient equilibrium, and in both every ownership claim is paid without default. -/
theorem regime_change_ge (E0 E1 : Economy I J (D × G)) (hθ : E1.θ = E0.θ)
    (hss0 : ∀ (i : I) (x x' : D × G → ℝ), E0.U i x < E0.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E0.U i x < E0.U i ((1 - t) • x + t • x'))
    (hns0 : ∀ (i : I) (x : D × G → ℝ), (∀ s, 0 ≤ x s) →
      ∃ x' : D × G → ℝ, (∀ s, 0 ≤ x' s) ∧ E0.U i x < E0.U i x')
    (hss1 : ∀ (i : I) (x x' : D × G → ℝ), E1.U i x < E1.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E1.U i x < E1.U i ((1 - t) • x + t • x'))
    (hns1 : ∀ (i : I) (x : D × G → ℝ), (∀ s, 0 ≤ x s) →
      ∃ x' : D × G → ℝ, (∀ s, 0 ≤ x' s) ∧ E1.U i x < E1.U i x') :
    (∃ p ∈ priceSimplex (D × G), ∃ x : I → D × G → ℝ, ∃ y : J → D × G → ℝ,
      (∀ j, y j ∈ E0.Y j ∧ ∀ y' ∈ E0.Y j, val p y' ≤ val p (y j)) ∧
      (∀ d g, ∑ i, x i (d, g) ≤ ∑ i, E0.ω i (d, g) + ∑ j, y j (d, g)) ∧
      (∀ i j, 0 ≤ E0.θ i j * val p (y j))) ∧
    (∃ p ∈ priceSimplex (D × G), ∃ x : I → D × G → ℝ, ∃ y : J → D × G → ℝ,
      (∀ j, y j ∈ E1.Y j ∧ ∀ y' ∈ E1.Y j, val p y' ≤ val p (y j)) ∧
      (∀ i, x i ∈ budgetU p (val p (E1.ω i) + ∑ j, E0.θ i j * val p (y j)) ∧
        ∀ x' ∈ budgetU p (val p (E1.ω i) + ∑ j, E0.θ i j * val p (y j)), E1.U i x' ≤ E1.U i (x i)) ∧
      (∀ d g, ∑ i, x i (d, g) ≤ ∑ i, E1.ω i (d, g) + ∑ j, y j (d, g)) ∧
      (∀ i j, 0 ≤ E0.θ i j * val p (y j)) ∧
      (∀ (x' : I → D × G → ℝ) (y' : J → D × G → ℝ), (∀ j, y' j ∈ E1.Y j) → (∀ i s, 0 ≤ x' i s) →
        (∀ s, ∑ i, x' i s ≤ ∑ i, E1.ω i s + ∑ j, y' j s) →
        (∀ i, E1.U i (x i) ≤ E1.U i (x' i)) → ∀ i, ¬ E1.U i (x i) < E1.U i (x' i))) := by
  obtain ⟨p0, hp0, x0, y0, hy0, -, hf0, -, -, hd0, -⟩ := general_dynamic E0 hss0 hns0
  obtain ⟨p1, hp1, x1, y1, hy1, hx1, hf1, -, he1, hd1, -⟩ := general_dynamic E1 hss1 hns1
  rw [hθ] at hx1 hd1
  exact ⟨⟨p0, hp0, x0, y0, hy0, hf0, hd0⟩, ⟨p1, hp1, x1, y1, hy1, hx1, hf1, hd1, he1⟩⟩

end Dynamic

#print axioms DynamicEconomy.val_single
#print axioms DynamicEconomy.val_add
#print axioms DynamicEconomy.val_sub
#print axioms DynamicEconomy.val_smul
#print axioms DynamicEconomy.price_pos
#print axioms DynamicEconomy.line_compact
#print axioms DynamicEconomy.line_convex
#print axioms DynamicEconomy.line_zero
#print axioms DynamicEconomy.line_full
#print axioms DynamicEconomy.line_off
#print axioms DynamicEconomy.val_use
#print axioms DynamicEconomy.energy_use
#print axioms DynamicEconomy.dividend_nonneg
#print axioms DynamicEconomy.general_dynamic
#print axioms DynamicEconomy.regime_change_ge

end DynamicEconomy
