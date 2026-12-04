import EndogenousShares

/-!
# Stage 848: the claims reserve as an enterprise of the economy (draft)

Stages 824 and 829 held a claims reserve outside the economy. Here the reserve is a storage technology owned like
any other enterprise: it can set aside up to `K` units of good `g` at date `d₀` and deliver them at date `d₁`,
`y = k (e_{d₁ g} − e_{d₀ g})` with `0 ≤ k ≤ K`.

* The reserve satisfies every requirement of an enterprise in Stages 840/846 (`Ystore_compact`, `Ystore_convex`,
  `zero_mem`, and capital calls bounded by `K` at date `d₀`, `Ystore_call`), so it can be added to any economy
  of those stages, and the equilibrium of Stage 846 then exists with the reserve inside it.
* At equilibrium prices the reserve is chosen by value maximisation (`reserve_choice`): it is full (`k = K`) when
  the good is worth more at the claims date than when it is set aside, `p(d₀, g) < p(d₁, g)`, and empty when it is
  worth less.
* Hence (`reserve_in_equilibrium`) in the equilibrium of Stage 846 every claim `C ≤ K` due at `d₁` is covered by
  the reserve when the claims-date price is higher, and no positive claim is covered when it is lower.

Not claimed: that the price condition holds (it is determined in equilibrium, and the reserve is empty when it
fails); that the evidence inflow of Stage 824 is part of the economy.
-/

noncomputable section
open scoped BigOperators
open Filter Topology GEOverlap MaximumTheorem ArrowDebreu SequentialEconomy EndogenousShares

namespace ReserveEconomy

variable {D G : Type*} [Fintype D] [Fintype G] [DecidableEq D] [DecidableEq G]

/-- One unit stored: `−1` of good `g` at `d₀`, `+1` at `d₁`. -/
def e (d₀ d₁ : D) (g : G) : D × G → ℝ := Pi.single (d₁, g) 1 - Pi.single (d₀, g) 1

/-- The reserve technology. -/
def Ystore (d₀ d₁ : D) (g : G) (K : ℝ) : Set (D × G → ℝ) := (fun k : ℝ => k • e d₀ d₁ g) '' Set.Icc 0 K

theorem Ystore_compact (d₀ d₁ : D) (g : G) (K : ℝ) : IsCompact (Ystore d₀ d₁ g K) :=
  isCompact_Icc.image (continuous_id.smul continuous_const)

theorem Ystore_convex (d₀ d₁ : D) (g : G) (K : ℝ) : Convex ℝ (Ystore d₀ d₁ g K) := by
  rintro _ ⟨k₁, hk₁, rfl⟩ _ ⟨k₂, hk₂, rfl⟩ a b ha hb hab
  refine ⟨a * k₁ + b * k₂, ⟨?_, ?_⟩, ?_⟩
  · nlinarith [hk₁.1, hk₂.1]
  · nlinarith [hk₁.2, hk₂.2]
  · simp only [smul_smul, add_smul]

theorem zero_mem (d₀ d₁ : D) (g : G) {K : ℝ} (hK : 0 ≤ K) : (0 : D × G → ℝ) ∈ Ystore d₀ d₁ g K :=
  ⟨0, ⟨le_rfl, hK⟩, zero_smul _ _⟩

/-- Capital called by the reserve: at most `K` units of `g` at `d₀`. -/
def call (d₀ : D) (g : G) (K : ℝ) : D × G → ℝ := K • Pi.single (d₀, g) 1

theorem Ystore_call (d₀ d₁ : D) (g : G) (K : ℝ) (h01 : d₀ ≠ d₁) :
    ∀ y ∈ Ystore d₀ d₁ g K, ∀ s, -call d₀ g K s ≤ y s := by
  rintro _ ⟨k, hk, rfl⟩ s
  have hne : (d₀, g) ≠ (d₁, g) := fun h => h01 (congrArg Prod.fst h)
  simp only [call, e, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
  by_cases hs : s = (d₀, g)
  · subst hs
    simp [hne]
    linarith [hk.2]
  · simp only [hs, if_false, mul_zero, neg_zero, sub_zero]
    split_ifs <;> nlinarith [hk.1]

/-- The value of storing `k` units. -/
theorem val_store (d₀ d₁ : D) (g : G) (p : D × G → ℝ) (k : ℝ) :
    val p (k • e d₀ d₁ g) = k * (p (d₁, g) - p (d₀, g)) := by
  simp only [val, e, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply, mul_sub,
    mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  ring

/-- **Value-maximising reserve.** -/
theorem reserve_choice (d₀ d₁ : D) (g : G) {K : ℝ} (hK : 0 ≤ K) (p y : D × G → ℝ)
    (hy : y ∈ Ystore d₀ d₁ g K) (hmax : ∀ y' ∈ Ystore d₀ d₁ g K, val p y' ≤ val p y) :
    (p (d₀, g) < p (d₁, g) → y = K • e d₀ d₁ g) ∧ (p (d₁, g) < p (d₀, g) → y = 0) := by
  obtain ⟨k, hk, rfl⟩ := hy
  constructor
  · intro hlt
    have h := hmax _ ⟨K, ⟨hK, le_rfl⟩, rfl⟩
    rw [val_store, val_store] at h
    have : K ≤ k := le_of_mul_le_mul_right h (by linarith)
    rw [le_antisymm hk.2 this]
  · intro hlt
    have h := hmax _ (zero_mem d₀ d₁ g hK)
    have h0 : val p (0 : D × G → ℝ) = 0 := by simp [val]
    rw [h0, val_store] at h
    have : k ≤ 0 := by nlinarith
    rw [le_antisymm this hk.1, zero_smul]

/-- **The reserve inside the Stage 846 equilibrium.** If enterprise `jr` is the reserve, then in the
equilibrium every claim `C ≤ K` at `d₁` is covered when the claims-date price is higher, and the reserve
is empty when it is lower. -/
theorem reserve_in_equilibrium {I J : Type*} [Fintype I] [Fintype J] [Nonempty D] [Nonempty G]
    (E : ShareEconomy I J D G) (jr : J) (d₀ d₁ : D) (g : G) {K : ℝ} (hK : 0 ≤ K)
    (hYr : E.Y jr = Ystore d₀ d₁ g K)
    (hss : ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x')) :
    ∃ p ∈ Pset D G, ∃ x : I → D × G → ℝ, ∃ y : J → D × G → ℝ,
      (∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
      (∀ t, ∑ i, x i t ≤ ∑ i, E.ω i t + ∑ j, y j t) ∧
      (∀ i d, 0 < vd p d (E.ω i) + ∑ j, E.φ p y i j * vd p d (y j)) ∧
      (p (d₀, g) < p (d₁, g) → ∀ C, C ≤ K → C ≤ y jr (d₁, g)) ∧
      (p (d₁, g) < p (d₀, g) → y jr = 0) := by
  obtain ⟨p, hp, x, y, hy, -, hf, hsol⟩ := E.share_equilibrium hss
  have hyr : y jr ∈ Ystore d₀ d₁ g K := hYr ▸ (hy jr).1
  have hmr : ∀ y' ∈ Ystore d₀ d₁ g K, val p y' ≤ val p (y jr) :=
    fun y' h => (hy jr).2 y' (hYr ▸ h)
  obtain ⟨h1, h2⟩ := reserve_choice d₀ d₁ g hK p (y jr) hyr hmr
  refine ⟨p, hp, x, y, hy, hf, hsol, fun hlt C hC => ?_, h2⟩
  rw [h1 hlt]
  by_cases h01 : d₀ = d₁
  · subst h01
    have hlt' := hlt
    exact absurd hlt' (lt_irrefl _)
  · have hne : (d₁, g) ≠ (d₀, g) := fun h => h01 (congrArg Prod.fst h).symm
    simp [e, Pi.single_apply, hne]
    exact hC

end ReserveEconomy
