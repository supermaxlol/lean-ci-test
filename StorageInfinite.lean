import EndogenousShares

/-!
# Stage 850: goods carried from one period to the next (draft)

In Stage 843 the infinite horizon was a sequence of separate period economies: nothing could be carried from one
period to the next. Here goods are carried physically. Period `t` is an economy of Stage 846 (`E t`, with shares set
in equilibrium). What a household holds at the end of period `t` is turned by a storage map `Λ` (for example: the
holdings of a storable good at the last date, less depreciation) into an addition to its endowment in period `t + 1`.

**Theorem (`storage_path`).** For every sequence of period economies and every storage map that turns non-negative
holdings into non-negative deliveries, there is an infinite path of period equilibria linked by storage: the
carry-in of period `0` is zero; at every period the prices, production and consumption form an equilibrium of
Stage 846 *for the economy whose endowments include the carry-in*; and the carry-in of period `t + 1` is exactly
`Λ` applied to what each household chose to hold in period `t`. So the quantity carried is chosen in equilibrium
and changes every later period's economy.

Supplied: the value a household places on holding goods for later, which is part of its period utility `U_t`
(it is not derived from next period's prices). Not claimed: that households foresee next period's prices
(perfect foresight across periods), dynamic optimality over the whole path, or efficiency.
-/

noncomputable section
open scoped BigOperators
open Filter Topology GEOverlap MaximumTheorem ArrowDebreu SequentialEconomy EndogenousShares

namespace StorageInfinite

variable {I J D G : Type*} [Fintype I] [Fintype J] [Fintype D] [Fintype G] [Nonempty D]
  [Nonempty G] [DecidableEq D] [DecidableEq G]

/-- An equilibrium of a Stage 846 economy. -/
def IsEq (E : ShareEconomy I J D G) (z : (D × G → ℝ) × (I → D × G → ℝ) × (J → D × G → ℝ)) : Prop :=
  z.1 ∈ Pset D G ∧
  (∀ j, z.2.2 j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val z.1 y' ≤ val z.1 (z.2.2 j)) ∧
  (∀ i, (∀ s, 0 ≤ z.2.1 i s) ∧
    (∀ d, vd z.1 d (z.2.1 i) ≤ vd z.1 d (E.ω i) + ∑ j, E.φ z.1 z.2.2 i j * vd z.1 d (z.2.2 j)) ∧
    ∀ x' : D × G → ℝ, (∀ s, 0 ≤ x' s) →
      (∀ d, vd z.1 d x' ≤ vd z.1 d (E.ω i) + ∑ j, E.φ z.1 z.2.2 i j * vd z.1 d (z.2.2 j)) →
      E.U i x' ≤ E.U i (z.2.1 i)) ∧
  (∀ s, ∑ i, z.2.1 i s ≤ ∑ i, E.ω i s + ∑ j, z.2.2 j s) ∧
  ∀ i d, 0 < vd z.1 d (E.ω i) + ∑ j, E.φ z.1 z.2.2 i j * vd z.1 d (z.2.2 j)

/-- Strict quasiconcavity used by Stage 846. -/
def SQC (E : ShareEconomy I J D G) : Prop :=
  ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
    E.U i x < E.U i ((1 - t) • x + t • x')

theorem exists_eq (E : ShareEconomy I J D G) (hss : SQC E) : ∃ z, IsEq E z := by
  obtain ⟨p, hp, x, y, h1, h2, h3, h4⟩ := E.share_equilibrium hss
  exact ⟨(p, x, y), hp, h1, h2, h3, h4⟩

/-- The economy with a non-negative carry-in added to the endowments. -/
def addEndow (E : ShareEconomy I J D G) (k : I → D × G → ℝ) (hk : ∀ i s, 0 ≤ k i s) :
    ShareEconomy I J D G :=
  { E with
    ω := fun i => E.ω i + k i
    ω_pos := fun i s => by
      show 0 < E.ω i s + k i s
      linarith [E.ω_pos i s, hk i s]
    funded := fun i s => by
      show _ < E.ω i s + k i s
      linarith [E.funded i s, hk i s]
    fundedAll := fun i s => by
      show _ < E.ω i s + k i s
      linarith [E.fundedAll i s, hk i s] }

theorem addEndow_SQC (E : ShareEconomy I J D G) (k : I → D × G → ℝ) (hk : ∀ i s, 0 ≤ k i s)
    (hss : SQC E) : SQC (addEndow E k hk) := hss

/-- Non-negative carry-ins. -/
abbrev Carry (I D G : Type*) := {k : I → D × G → ℝ // ∀ i s, 0 ≤ k i s}

variable (E : ℕ → ShareEconomy I J D G) (hss : ∀ t, SQC (E t))
  (Λ : (D × G → ℝ) → D × G → ℝ) (hΛ : ∀ x : D × G → ℝ, (∀ s, 0 ≤ x s) → ∀ s, 0 ≤ Λ x s)

/-- The chosen equilibrium of period `t` given its carry-in. -/
def eqAt (t : ℕ) (k : Carry I D G) : (D × G → ℝ) × (I → D × G → ℝ) × (J → D × G → ℝ) :=
  Classical.choose (exists_eq (addEndow (E t) k.1 k.2) (addEndow_SQC _ _ _ (hss t)))

theorem eqAt_spec (t : ℕ) (k : Carry I D G) : IsEq (addEndow (E t) k.1 k.2) (eqAt E hss t k) :=
  Classical.choose_spec (exists_eq (addEndow (E t) k.1 k.2) (addEndow_SQC _ _ _ (hss t)))

/-- Carry-ins along the path. -/
def carry : ℕ → Carry I D G
  | 0 => ⟨0, fun _ _ => le_rfl⟩
  | t + 1 => ⟨fun i => Λ ((eqAt E hss t (carry t)).2.1 i),
      fun i => hΛ _ ((eqAt_spec E hss t (carry t)).2.2.1 i).1⟩

/-- **An infinite path of period equilibria linked by storage.** -/
theorem storage_path :
    ∃ (k : ℕ → Carry I D G) (z : ℕ → (D × G → ℝ) × (I → D × G → ℝ) × (J → D × G → ℝ)),
      (k 0).1 = 0 ∧
      (∀ t, IsEq (addEndow (E t) (k t).1 (k t).2) (z t)) ∧
      ∀ t i, (k (t + 1)).1 i = Λ ((z t).2.1 i) := by
  refine ⟨carry E hss Λ hΛ, fun t => eqAt E hss t (carry E hss Λ hΛ t), rfl,
    fun t => eqAt_spec E hss t _, fun t i => rfl⟩

/-- A storage map: holdings of good `g` at date `d₁` arrive, after depreciation `δ`, as good `g` at
date `d₀` of the next period. -/
def storeMap (d₀ d₁ : D) (g : G) (δ : ℝ) (x : D × G → ℝ) : D × G → ℝ :=
  fun s => if s = (d₀, g) then (1 - δ) * x (d₁, g) else 0

theorem storeMap_nonneg (d₀ d₁ : D) (g : G) {δ : ℝ} (hδ : δ ≤ 1) (x : D × G → ℝ)
    (hx : ∀ s, 0 ≤ x s) (s : D × G) : 0 ≤ storeMap d₀ d₁ g δ x s := by
  unfold storeMap
  split_ifs
  · exact mul_nonneg (by linarith) (hx _)
  · exact le_rfl

end StorageInfinite
