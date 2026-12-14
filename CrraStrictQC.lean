import PriceUnique
import StrictPoolCRRA

/-! Stage 675 (draft): CRRA certainty equivalents satisfy stage 674's `StrictQC`, so CRRA Fisher markets with
independent payoffs have unique holdings and unique prices. This removes the one on-paper step of 674.

Holdings `z` pay `pay R z s = Σ_j R s j z_j` in state `s`. The value `M k z` is a certainty equivalent:
`φ k (M k z) = U k (pay R z)` for an expected-utility index `U k` and a monotone `φ k`.

(i)   `strictQC_of_ce` (general): suppose payoffs are injective (independent columns, 516's `hinj`), `U k` is
      strictly midpoint-concave on a midpoint-closed set `D` of payoff vectors that contains `pay R z` whenever
      `M k z > 0`, and `φ k` is monotone on `(0, ∞)`. Then `StrictQC M`. Proof: distinct holdings have distinct
      payoffs; equal values give equal utility indices; the midpoint's payoff is the midpoint of payoffs, so its
      index is strictly larger, and monotonicity of `φ k` turns that into a strictly larger value.
(ii)  `EU_mid`: expected CRRA utility `Σ_s π_s ut δ (a_s)` with all `π_s > 0` and curvature `δ > −1`
      (stage 585's `ut`: log at `δ = 0`; relative risk aversion `1 + δ`) is strictly midpoint-concave on
      strictly positive payoff vectors (585 `ut_strict` state by state).
(iii) `crra_strictQC`: CRRA certainty equivalents (`ut δ_k (M k z) = Σ π_k s ut δ_k (pay R z s)`) satisfy
      `StrictQC`, provided payoffs are strictly positive in every state wherever the value is positive
      (`hpos`; automatic when relative risk aversion is at least one, since a zero state then gives value 0).
(iv)  `crra_prices_unique`: with 674, CRRA Fisher markets (concave, homogeneous, coordinate-differentiable
      certainty equivalents) with independent payoffs have unique equilibrium holdings and prices.

Not claimed: holdings with zero payoff in some state when relative risk aversion is below one (excluded by
`hpos`); concavity, homogeneity and differentiability of the CRRA certainty equivalent are taken as hypotheses
here, as in 662/674.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Set Finset

namespace CrraStrictQC
open MixedFisher FisherUnique PriceUnique CombinedCycle StrictPoolCRRA

variable {ι J Sx : Type*} [Fintype ι] [Fintype J] [DecidableEq J] [Fintype Sx] [Nonempty ι]
variable {M : ι → (J → ℝ) → ℝ}

/-- State payoffs of holdings `z`. -/
def pay (R : Sx → J → ℝ) (z : J → ℝ) : Sx → ℝ := fun s => ∑ j, R s j * z j

omit [DecidableEq J] [Fintype Sx] in
lemma pay_mid (R : Sx → J → ℝ) (z w : J → ℝ) :
    pay R ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w) = (1 / 2 : ℝ) • pay R z + (1 / 2 : ℝ) • pay R w := by
  funext s
  simp only [pay, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
  congr 1 <;> exact sum_congr rfl fun j _ => by ring

omit [Fintype ι] [Nonempty ι] in
omit [DecidableEq J] [Fintype Sx] in
/-- (i) Certainty equivalents of strictly concave indices are strictly quasi-concave. -/
theorem strictQC_of_ce {R : Sx → J → ℝ} (hinj : ∀ z w : J → ℝ, pay R z = pay R w → z = w)
    {D : Set (Sx → ℝ)} (hD : ∀ a ∈ D, ∀ b ∈ D, (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ D)
    {φ : ι → ℝ → ℝ} (hφ : ∀ k x y, 0 < x → x ≤ y → φ k x ≤ φ k y)
    {U : ι → (Sx → ℝ) → ℝ}
    (hU : ∀ k, ∀ a ∈ D, ∀ b ∈ D, a ≠ b →
      (U k a + U k b) / 2 < U k ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b))
    (hRD : ∀ k, ∀ z ∈ (C : Set (J → ℝ)), 0 < M k z → pay R z ∈ D)
    (hce : ∀ k, ∀ z ∈ (C : Set (J → ℝ)), pay R z ∈ D → 0 < M k z ∧ φ k (M k z) = U k (pay R z)) :
    StrictQC M := by
  intro k z w hz hw hMz hzw hne
  have hDz := hRD k z hz hMz
  have hDw := hRD k w hw (by rw [← hzw]; exact hMz)
  have hpne : pay R z ≠ pay R w := fun h => hne (hinj z w h)
  have hUe : U k (pay R z) = U k (pay R w) := by
    rw [← (hce k z hz hDz).2, ← (hce k w hw hDw).2, hzw]
  have hmC : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w ∈ (C : Set (J → ℝ)) := fun j => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hz j, hw j]
  have hpm := pay_mid R z w
  have hDm : pay R ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w) ∈ D := by
    rw [hpm]
    exact hD _ hDz _ hDw
  have hlt := hU k _ hDz _ hDw hpne
  rw [← hpm, ← hUe] at hlt
  obtain ⟨hm0, hmφ⟩ := hce k _ hmC hDm
  by_contra hle
  push Not at hle
  have h := hφ k _ _ hm0 hle
  rw [hmφ, (hce k z hz hDz).2] at h
  linarith

/-- Expected CRRA utility of a payoff vector. -/
def EU (δ : ℝ) (π a : Sx → ℝ) : ℝ := ∑ s, π s * ut δ (a s)

/-- (ii) Expected CRRA utility is strictly midpoint-concave on positive payoffs. -/
theorem EU_mid {δ : ℝ} (hδ : -1 < δ) {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) {a b : Sx → ℝ}
    (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s) (hab : a ≠ b) :
    (EU δ π a + EU δ π b) / 2 < EU δ π ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) := by
  obtain ⟨s, hs⟩ : ∃ s, a s ≠ b s := by
    by_contra h
    push Not at h
    exact hab (funext h)
  have hk : ∀ t, a t ≠ b t →
      (ut δ (a t) + ut δ (b t)) / 2 < ut δ ((1 / 2 : ℝ) * a t + (1 / 2 : ℝ) * b t) := fun t h => by
    have := ut_strict hδ (ha t) (hb t) h (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    linarith
  have hpt : ∀ t, π t * ((ut δ (a t) + ut δ (b t)) / 2) ≤
      π t * ut δ ((1 / 2 : ℝ) * a t + (1 / 2 : ℝ) * b t) := fun t => by
    by_cases h : a t = b t
    · rw [h, show (1 / 2 : ℝ) * b t + 1 / 2 * b t = b t by ring]
      apply le_of_eq
      ring
    · exact mul_le_mul_of_nonneg_left (hk t h).le (hπ t).le
  calc (EU δ π a + EU δ π b) / 2 = ∑ t, π t * ((ut δ (a t) + ut δ (b t)) / 2) := by
        unfold EU
        rw [← sum_add_distrib, sum_div]
        exact sum_congr rfl fun t _ => by ring
    _ < ∑ t, π t * ut δ ((1 / 2 : ℝ) * a t + (1 / 2 : ℝ) * b t) :=
        sum_lt_sum (fun t _ => hpt t) ⟨s, mem_univ s, mul_lt_mul_of_pos_left (hk s hs) (hπ s)⟩
    _ = EU δ π ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) := by
        unfold EU
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

omit [Fintype ι] [Nonempty ι] [DecidableEq J] in
/-- (iii) CRRA certainty equivalents satisfy `StrictQC`. -/
theorem crra_strictQC {R : Sx → J → ℝ} (hinj : ∀ z w : J → ℝ, pay R z = pay R w → z = w)
    {δ : ι → ℝ} (hδ : ∀ k, -1 < δ k) {π : ι → Sx → ℝ} (hπ : ∀ k s, 0 < π k s)
    (hpos : ∀ k, ∀ z ∈ (C : Set (J → ℝ)), 0 < M k z → ∀ s, 0 < pay R z s)
    (hce : ∀ k, ∀ z ∈ (C : Set (J → ℝ)), (∀ s, 0 < pay R z s) →
      0 < M k z ∧ ut (δ k) (M k z) = EU (δ k) (π k) (pay R z)) :
    StrictQC M :=
  strictQC_of_ce (D := {a | ∀ s, 0 < a s}) (φ := fun k => ut (δ k))
    (U := fun k => EU (δ k) (π k)) hinj
    (fun a ha b hb s => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [ha s, hb s])
    (fun k _ _ hx hxy => ut_mono (δ k) hx hxy)
    (fun k a ha b hb hab => EU_mid (hδ k) (hπ k) ha hb hab)
    hpos hce

omit [Nonempty ι] in
/-- (iv) CRRA Fisher markets with independent payoffs: unique holdings and unique prices. -/
theorem crra_prices_unique {B : ι → ℝ} {R : Sx → J → ℝ}
    (hinj : ∀ z w : J → ℝ, pay R z = pay R w → z = w)
    {δ : ι → ℝ} (hδ : ∀ k, -1 < δ k) {π : ι → Sx → ℝ} (hπ : ∀ k s, 0 < π k s)
    (hpos : ∀ k, ∀ z ∈ (C : Set (J → ℝ)), 0 < M k z → ∀ s, 0 < pay R z s)
    (hce : ∀ k, ∀ z ∈ (C : Set (J → ℝ)), (∀ s, 0 < pay R z s) →
      0 < M k z ∧ ut (δ k) (M k z) = EU (δ k) (π k) (pay R z))
    (hhom : ∀ k z (t : ℝ), z ∈ C → 0 < t → M k (t • z) = t * M k z)
    (hconc : ∀ k, ConcaveOn ℝ C (M k)) (hB : ∀ k, 0 < B k)
    {Dv : ι → (J → ℝ) → J → ℝ}
    (hD : ∀ k z j, z ∈ C → 0 < z j →
      HasDerivAt (fun t : ℝ => M k (z + t • Pi.single j (1 : ℝ))) (Dv k z j) 0)
    {x x' : ι → J → ℝ} {q q' : J → ℝ} (he : Eqm B M x q) (he' : Eqm B M x' q') :
    x = x' ∧ q = q' := by
  have hsq := crra_strictQC hinj hδ hπ hpos hce
  exact ⟨holdings_unique hhom hconc hsq hB he he', prices_unique hhom hconc hsq hB hD he he'⟩

end CrraStrictQC

end

#print axioms CrraStrictQC.strictQC_of_ce
#print axioms CrraStrictQC.crra_strictQC
#print axioms CrraStrictQC.crra_prices_unique
